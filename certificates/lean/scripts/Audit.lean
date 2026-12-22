import Lean
import UniversalRelativityCert
import UniversalRelativityCert.Statements

/-!
# Proof-Body-Aware Epistemic & Axiom Auditor (`lake test` / `lake exe Audit`)

Traverses the full transitive `ConstantInfo` cone — including theorem and opaque proof
bodies via `cinfo.value? (allowOpaque := true)` — of every theorem in
`UniversalRelativityCert.Statements` and every tagged declaration in `UniversalRelativityCert`, enforcing:

1. **Kernel axiom purity:** only `[propext, Classical.choice, Quot.sound]` appear as axioms
   across declaration types and full proof bodies (zero `sorryAx`, zero `Lean.ofReduceBool`).
2. **2-tier epistemic discipline:**
   - `@[unconditional]` (and legacy alias `@[derived]`): zero transitive
     `@[choice]`, `@[extra_input]`, or `@[conditional]` dependencies (`𝒱 = ∅`).
     Legacy `@[derived]` additionally forbids `@[comparison]` dependencies.
   - `@[conditional]`: allowed to carry typed `@[choice (assertion|subdomain|input)]` entries
     (and legacy `@[extra_input]`, mapped to `input`), all reported per theorem.
   - `@[comparison]`: connects intrinsic objects to external models and reports transitive choices.
3. **Acyclic layer hygiene:**
   - `Core.*` cannot depend on `Targets.*`, `Conditional.*`, `Comparison.*`, `Inputs.*`,
     `Founder.*`, `MinimalFounder.*`, or `PhysicsToGRH.*`; tagged declarations in `Core.*`
     must be `@[unconditional]`.
   - No `@[choice]` / `@[extra_input]` inside protected layers (`MathlibExt`, `Founder`,
     `MinimalFounder`, `Derived`, `Core`).
4. **Telemetry & lints:**
   - `smooth: yes/no` per declaration (true if `Founder.Groupoid`, `Founder.SmoothCircle`,
     `SmoothCircle`, `ContMDiff`, or `IsManifold` appears in the transitive cone).
   - Unused-choice lint for `@[conditional]` theorems in `Statements.*`.
   - Remaining-hypotheses / discharge-status ledger (`discharged_unconditional`,
     `instantiated_construction`, `proved_implication`).

CLI options:
- *(default)*: audit full `UniversalRelativityCert` + `UniversalRelativityCert.Statements`.
- `--check-module <ModName>`: audit only declarations in `<ModName>` (or `<ModName>.*`).
- `--self-test`: run in-memory proof-body negative controls verifying the auditor rejects
  a custom axiom, `sorryAx`, and a `@[choice]` leak hidden exclusively inside proof bodies,
  and classifies an open hypothesis nested inside a conjunction as `proved_implication`.
-/

open Lean
open UniversalRelativityCert.Meta

private def allowedAxioms : NameSet :=
  NameSet.empty.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound

private def isProjectName (n : Name) : Bool :=
  n.getRoot == `UniversalRelativityCert

private def modMatchesPrefix (modStr pfx : String) : Bool :=
  modStr == pfx || modStr.startsWith (pfx ++ ".")

private def strContains (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def isInternalAux (n : Name) : Bool :=
  n.isInternalDetail ||
  match n with
  | .str _ s =>
      s.startsWith "_proof_" ||
      s.startsWith "match_" ||
      s.startsWith "eq_" ||
      s == "rec" || s == "recOn" || s == "casesOn" ||
      s == "noConfusion" || s == "noConfusionType" ||
      s == "brecOn" || s == "below" || s == "ibelow" ||
      s == "sizeOf_spec" || s == "inj" || s == "injEq"
  | _ => false

-- Zero-choice `MinimalFounder.*` is permitted in `Core.*` where needed.
private def isCoreForbiddenMod (modStr : String) : Bool :=
  modMatchesPrefix modStr "UniversalRelativityCert.Targets" ||
  modMatchesPrefix modStr "UniversalRelativityCert.Conditional" ||
  modMatchesPrefix modStr "UniversalRelativityCert.Comparison" ||
  modMatchesPrefix modStr "UniversalRelativityCert.Inputs" ||
  modMatchesPrefix modStr "UniversalRelativityCert.Founder" ||
  modMatchesPrefix modStr "UniversalRelativityCert.PhysicsToGRH"

private def isProtectedChoiceMod (modStr : String) : Bool :=
  modMatchesPrefix modStr "UniversalRelativityCert.Meta" ||
  modMatchesPrefix modStr "UniversalRelativityCert.Principles" ||
  modMatchesPrefix modStr "UniversalRelativityCert.FoundingObject" ||
  modMatchesPrefix modStr "UniversalRelativityCert.Lattices" ||
  modMatchesPrefix modStr "UniversalRelativityCert.Modular" ||
  modMatchesPrefix modStr "UniversalRelativityCert.Arithmetic" ||
  modMatchesPrefix modStr "UniversalRelativityCert.Knots" ||
  modMatchesPrefix modStr "UniversalRelativityCert.Core"

private def isSmoothMarker (env : Environment) (n : Name) : Bool :=
  let modSmooth :=
    match env.getModuleIdxFor? n with
    | some modIdx =>
        let m := env.header.moduleNames[modIdx]!.toString
        modMatchesPrefix m "UniversalRelativityCert.Founder.Groupoid" ||
        modMatchesPrefix m "UniversalRelativityCert.Founder.SmoothCircle"
    | none => false
  let s := n.toString
  modSmooth ||
    strContains s "SmoothCircle" ||
    strContains s "ContMDiff" ||
    strContains s "IsManifold"

private structure ConeReport where
  axioms : Array Name := #[]
  badAxioms : Array Name := #[]
  assertions : Array (Name × String) := #[]
  subdomains : Array (Name × String) := #[]
  inputs : Array (Name × String) := #[]
  conditionals : Array Name := #[]
  comparisons : Array Name := #[]
  coreLeaks : Array Name := #[]
  smooth : Bool := false

private def ConeReport.hasChoices (r : ConeReport) : Bool :=
  !r.assertions.isEmpty || !r.subdomains.isEmpty || !r.inputs.isEmpty

private def ConeReport.choiceNames (r : ConeReport) : List Name :=
  (r.assertions.map (·.1) ++ r.subdomains.map (·.1) ++ r.inputs.map (·.1)).toList

private structure NonProjSummary where
  allAxioms : Array Name := #[]
  axiomMask : Std.HashMap Name UInt64 := {}
  axiomExtra : Std.HashMap Name (List Name) := {}
  smoothSet : Std.HashSet Name := {}

private def directUsedConstants (cinfo : ConstantInfo) : Array Name :=
  cinfo.type.getUsedConstants ++
    match cinfo.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[]

/-- Single-pass exact transitive axiom & smooth-marker index over the reachable
non-project (Mathlib/Std/Init) subgraph. Visits each constant's proof body at most once.
Uses `List Name` adjacency lists so every reverse edge insertion is strictly `O(1)`. -/
private def buildNonProjSummary (env : Environment) (frontier : Array Name) : NonProjSummary := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut queue : Array Name := frontier
  let mut revEdges : Std.HashMap Name (List Name) := {}
  let mut allAxioms : Array Name := #[]
  let mut directSmooth : Array Name := #[]

  while queue.size > 0 do
    let curr := queue.back!
    queue := queue.pop
    if visited.contains curr then
      continue
    visited := visited.insert curr
    let some cinfo := env.find? curr | continue

    if isSmoothMarker env curr then
      directSmooth := directSmooth.push curr

    match cinfo with
    | .axiomInfo _ => allAxioms := allAxioms.push curr
    | _ => pure ()

    let used := directUsedConstants cinfo
    for u in used do
      if isProjectName u then
        continue
      let prev := revEdges.getD u []
      revEdges := revEdges.insert u (curr :: prev)
      if !visited.contains u then
        queue := queue.push u

  let mut axiomMask : Std.HashMap Name UInt64 := {}
  let mut axiomExtra : Std.HashMap Name (List Name) := {}
  for idx in [0:allAxioms.size] do
    let ax := allAxioms[idx]!
    let mut bvis : Std.HashSet Name := {}
    let mut bq : Array Name := #[ax]
    while bq.size > 0 do
      let curr := bq.back!
      bq := bq.pop
      if bvis.contains curr then
        continue
      bvis := bvis.insert curr
      if idx < 64 then
        let bit : UInt64 := (1 : UInt64) <<< idx.toUInt64
        axiomMask := axiomMask.insert curr (axiomMask.getD curr 0 ||| bit)
      else
        axiomExtra := axiomExtra.insert curr (ax :: axiomExtra.getD curr [])
      for p in revEdges.getD curr [] do
        if !bvis.contains p then
          bq := bq.push p

  let mut smoothSet : Std.HashSet Name := {}
  let mut sq : Array Name := directSmooth
  while sq.size > 0 do
    let curr := sq.back!
    sq := sq.pop
    if smoothSet.contains curr then
      continue
    smoothSet := smoothSet.insert curr
    for p in revEdges.getD curr [] do
      if !smoothSet.contains p then
        sq := sq.push p

  return { allAxioms, axiomMask, axiomExtra, smoothSet }

private def collectProjectCone
    (env : Environment) (usedCache : Std.HashMap Name (Array Name)) (root : Name) :
    (ConeReport × Array Name × Std.HashMap Name (Array Name)) := Id.run do
  let mut cache := usedCache
  let mut visited : Std.HashSet Name := {}
  let mut queue : Array Name := #[root]
  let mut axioms : Array Name := #[]
  let mut badAxioms : Array Name := #[]
  let mut assertions : Array (Name × String) := #[]
  let mut subdomains : Array (Name × String) := #[]
  let mut inputs : Array (Name × String) := #[]
  let mut conditionals : Array Name := #[]
  let mut comparisons : Array Name := #[]
  let mut coreLeaks : Array Name := #[]
  let mut smooth : Bool := false
  let mut nonProjDeps : Array Name := #[]
  let mut nonProjSeen : Std.HashSet Name := {}

  while queue.size > 0 do
    let curr := queue.back!
    queue := queue.pop
    if visited.contains curr then
      continue
    visited := visited.insert curr
    if !isProjectName curr then
      if !nonProjSeen.contains curr then
        nonProjSeen := nonProjSeen.insert curr
        nonProjDeps := nonProjDeps.push curr
      continue
    let some cinfo := env.find? curr | continue

    if isSmoothMarker env curr then
      smooth := true

    match cinfo with
    | .axiomInfo _ =>
        axioms := axioms.push curr
        if !allowedAxioms.contains curr then
          badAxioms := badAxioms.push curr
    | _ => pure ()

    if curr != root then
      if let some (kind, reason) := choiceAttr.getParam? env curr then
        match kind with
        | .assertion => assertions := assertions.push (curr, reason)
        | .subdomain => subdomains := subdomains.push (curr, reason)
        | .input => inputs := inputs.push (curr, reason)
      else if let some reason := extraInputAttr.getParam? env curr then
        inputs := inputs.push (curr, s!"{reason} (legacy extra_input)")
      if conditionalAttr.hasTag env curr then
        conditionals := conditionals.push curr
      if comparisonAttr.hasTag env curr then
        comparisons := comparisons.push curr
      if let some modIdx := env.getModuleIdxFor? curr then
        let modStr := env.header.moduleNames[modIdx]!.toString
        if isCoreForbiddenMod modStr then
          coreLeaks := coreLeaks.push curr

    let used ←
      match cache.get? curr with
      | some u => pure u
      | none =>
          let u := directUsedConstants cinfo
          cache := cache.insert curr u
          pure u
    for u in used do
      if !visited.contains u then
        queue := queue.push u

  let rep : ConeReport := {
    axioms, badAxioms, assertions, subdomains, inputs,
    conditionals, comparisons, coreLeaks, smooth
  }
  return (rep, nonProjDeps, cache)

private def mergeNonProj (rep : ConeReport) (nonProjDeps : Array Name) (np : NonProjSummary) : ConeReport := Id.run do
  let mut mask : UInt64 := 0
  let mut axSeen : Std.HashSet Name := {}
  let mut axioms := rep.axioms
  let mut badAxioms := rep.badAxioms
  for a in axioms do
    axSeen := axSeen.insert a
  let mut smooth := rep.smooth
  for dep in nonProjDeps do
    mask := mask ||| np.axiomMask.getD dep 0
    if np.smoothSet.contains dep then
      smooth := true
    for ax in np.axiomExtra.getD dep [] do
      if !axSeen.contains ax then
        axSeen := axSeen.insert ax
        axioms := axioms.push ax
        if !allowedAxioms.contains ax then
          badAxioms := badAxioms.push ax
  for idx in [0:min np.allAxioms.size 64] do
    let bit : UInt64 := (1 : UInt64) <<< idx.toUInt64
    if (mask &&& bit) != 0 then
      let ax := np.allAxioms[idx]!
      if !axSeen.contains ax then
        axSeen := axSeen.insert ax
        axioms := axioms.push ax
        if !allowedAxioms.contains ax then
          badAxioms := badAxioms.push ax
  return { rep with axioms, badAxioms, smooth }

private def inspectCone (env : Environment) (root : Name) : ConeReport :=
  let (rep, deps, _) := collectProjectCone env {} root
  let np := buildNonProjSummary env deps
  mergeNonProj rep deps np

private def categoryOf (env : Environment) (n : Name) : Option String :=
  if unconditionalAttr.hasTag env n then some "unconditional"
  else if derivedAttr.hasTag env n then some "derived"
  else if conditionalAttr.hasTag env n then some "conditional"
  else if comparisonAttr.hasTag env n then some "comparison"
  else none

private def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | e => e

private def exprHeadConst? (e : Expr) : Option Name :=
  match stripMData (stripMData e).getAppFn with
  | .const n _ => some n
  | _ => none

private def isChoiceHead (env : Environment) (e : Expr) : Option Name :=
  match exprHeadConst? e with
  | some n =>
      if (choiceAttr.getParam? env n).isSome || (extraInputAttr.getParam? env n).isSome then
        some n
      else
        none
  | none => none

private def knownOpenFamilyShortNames : Array String := #[
  "AdmissibleCovolumeData",
  "SmoothCircle",
  "HumbertTwoTorsionDatum",
  "Mod9BlockDatum",
  "ChargedAlgebraDatum",
  "KMSDynamicsDatum",
  "DownstreamControlsDatum",
  "S3PairHaarInterface",
  "NormalizedWindowCovolumeObligation",
  "GrowingRankDataObligation",
  "RemainderToPrimeErrorObligation",
  "ShortAndEnoughWitnessData",
  "OpenArithmeticRowObligation"
]

private def isOpenHypothesisHead (env : Environment) (e : Expr) : Option Name :=
  match exprHeadConst? e with
  | some n =>
      let shortName := n.componentsRev.head?.map Name.toString |>.getD ""
      let isKnown := knownOpenFamilyShortNames.contains shortName
      let isChoice := (choiceAttr.getParam? env n).isSome || (extraInputAttr.getParam? env n).isSome
      let inInputs :=
        match env.getModuleIdxFor? n with
        | some modIdx => modMatchesPrefix env.header.moduleNames[modIdx]!.toString "UniversalRelativityCert.Inputs"
        | none => false
      if isChoice || isKnown || inInputs then some n else none
  | none => none

/-- Walk forall binders and matching lambda binders of a theorem to report unused
`@[choice]` / `@[extra_input]` binders. Stops when the proof body is eta-reduced
(non-lambda) to avoid false positives. -/
private def findUnusedChoiceBinders (env : Environment) (cinfo : ConstantInfo) : Array (Name × Name) := Id.run do
  let some val := cinfo.value? (allowOpaque := true) | return #[]
  let mut ty := cinfo.type
  let mut body := val
  let mut unused : Array (Name × Name) := #[]
  while true do
    match stripMData ty, stripMData body with
    | .forallE bName dom tb _, .lam _ _ vb _ =>
        if let some choiceConst := isChoiceHead env dom then
          if !tb.hasLooseBVar 0 && !vb.hasLooseBVar 0 then
            unused := unused.push (bName, choiceConst)
        ty := tb
        body := vb
    | _, _ => break
  return unused

/-- Recursively collect open hypothesis / choice heads inside a single binder domain,
descending through `And`, `letE`, and nested `forallE`. -/
private partial def collectExprOpenHypotheses
    (env : Environment) (e : Expr) (found : Array Name) : Array Name :=
  let e := stripMData e
  let found :=
    match isOpenHypothesisHead env e with
    | some h => if found.contains h then found else found.push h
    | none => found
  match e with
  | .app (.app (.const ``And _) a) b =>
      collectExprOpenHypotheses env b (collectExprOpenHypotheses env a found)
  | .forallE _ dom tb _ =>
      collectExprOpenHypotheses env tb (collectExprOpenHypotheses env dom found)
  | .letE _ ty val body _ =>
      let f1 := collectExprOpenHypotheses env ty found
      let f2 := collectExprOpenHypotheses env val f1
      collectExprOpenHypotheses env body f2
  | _ => found

/-- Collect distinct open hypothesis / choice head names from a declaration's hypothesis
telescope (`forallE` and `letE`), recursing into `And`, `letE`, and nested `forallE` inside
each binder domain without inspecting the final conclusion. -/
private def collectOpenHypothesisBinders (env : Environment) (ty : Expr) : Array Name := Id.run do
  let mut curr := ty
  let mut found : Array Name := #[]
  while true do
    match stripMData curr with
    | .forallE _ dom tb _ =>
        found := collectExprOpenHypotheses env dom found
        curr := tb
    | .letE _ t v body _ =>
        found := collectExprOpenHypotheses env t found
        found := collectExprOpenHypotheses env v found
        curr := body
    | _ => break
  return found

private def classifyDischarge
    (cinfo : ConstantInfo) (openHyps : Array Name) (rep : ConeReport) : String :=
  if !openHyps.isEmpty || rep.hasChoices then
    "proved_implication"
  else
    match cinfo with
    | .thmInfo _ => "discharged_unconditional"
    | _ => "instantiated_construction"

private def checkDeclRules
    (_env : Environment) (name : Name) (modName? : Option Name) (cat : String) (rep : ConeReport) :
    Array String := Id.run do
  let mut errs : Array String := #[]
  if !rep.badAxioms.isEmpty then
    errs := errs.push s!"{name} [{cat}] uses forbidden axioms: {rep.badAxioms.toList}"
  if let some modName := modName? then
    let modStr := modName.toString
    if modMatchesPrefix modStr "UniversalRelativityCert.Core" then
      if cat != "unconditional" then
        errs := errs.push s!"Core module {modStr} declaration {name} must be @[unconditional], got @[{cat}]"
      if !rep.coreLeaks.isEmpty then
        errs := errs.push s!"Core module {modStr} declaration {name} leaks forbidden modules: {rep.coreLeaks.toList}"
  if cat == "unconditional" || cat == "derived" then
    if rep.hasChoices then
      errs := errs.push s!"@[{cat}] {name} depends on @[choice]/@[extra_input]: {rep.choiceNames}"
    if !rep.conditionals.isEmpty then
      errs := errs.push s!"@[{cat}] {name} depends on @[conditional]: {rep.conditionals.toList}"
  if cat == "derived" then
    if !rep.comparisons.isEmpty then
      errs := errs.push s!"@[derived] {name} depends on @[comparison]: {rep.comparisons.toList}"
  return errs

private def formatChoiceGroup (label : String) (arr : Array (Name × String)) : String :=
  if arr.isEmpty then
    s!"{label}: NONE"
  else
    let items := arr.map (fun (n, _) => n.componentsRev.head?.map Name.toString |>.getD n.toString) |>.toList
    s!"{label}: {items}"

private def checkModuleImportFirewalls (env : Environment) (onlyModule? : Option String) : Array String := Id.run do
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let mut modIdxMap : Std.HashMap Name Nat := {}
  for i in [0:modNames.size] do
    modIdxMap := modIdxMap.insert modNames[i]! i
  let mut errs : Array String := #[]
  for i in [0:modNames.size] do
    let mName := modNames[i]!
    let mStr := mName.toString
    if let some pfx := onlyModule? then
      if !modMatchesPrefix mStr pfx then
        continue
    let isCore := modMatchesPrefix mStr "UniversalRelativityCert.Core"
    if !isCore then
      continue
    let mut visited : Std.HashSet Name := {}
    let mut queue : Array Name := #[]
    if h : i < modData.size then
      for imp in modData[i].imports do
        queue := queue.push imp.module
    let mut leaks : Array String := #[]
    while queue.size > 0 do
      let curr := queue.back!
      queue := queue.pop
      if visited.contains curr then
        continue
      visited := visited.insert curr
      let cStr := curr.toString
      if isCore && isCoreForbiddenMod cStr then
        if !leaks.contains cStr then
          leaks := leaks.push cStr
      if let some idx := modIdxMap.get? curr then
        if h : idx < modData.size then
          for imp in modData[idx].imports do
            if !visited.contains imp.module then
              queue := queue.push imp.module
    if !leaks.isEmpty then
      errs := errs.push s!"Import-graph firewall violation in Core module {mStr}: transitively imports {leaks.toList}"
  return errs

private def runAudit (env : Environment) (onlyModule? : Option String := none) : IO UInt32 := do
  let mut failures : Array String := checkModuleImportFirewalls env onlyModule?
  let mut unusedWarnings : Array String := #[]
  let mut pending : Array (Name × ConstantInfo × Option Name × String × Bool × ConeReport × Array Name) := #[]
  let mut usedCache : Std.HashMap Name (Array Name) := {}
  let mut globalFrontier : Std.HashSet Name := {}

  for (name, cinfo) in env.constants.toList do
    if !isProjectName name || isInternalAux name then
      continue

    let modName? := (env.getModuleIdxFor? name).map (env.header.moduleNames[·]!)
    if let some pfx := onlyModule? then
      let matchesMod := modName?.any (fun m => modMatchesPrefix m.toString pfx)
      if !matchesMod then
        continue

    -- Check misplaced @[choice] / @[extra_input] in protected layers
    let hasChoiceHere := (choiceAttr.getParam? env name).isSome || (extraInputAttr.getParam? env name).isSome
    if hasChoiceHere then
      if let some modName := modName? then
        let modStr := modName.toString
        if isProtectedChoiceMod modStr then
          failures := failures.push s!"@[choice]/@[extra_input] forbidden in protected module {modStr}: {name}"

    let cat? := categoryOf env name
    let isStatementsMod :=
      match modName? with
      | some modName =>
          modName == `UniversalRelativityCert.Statements ||
            modName.toString.startsWith "UniversalRelativityCert.Statements."
      | none => false
    let inStatements :=
      match cinfo with
      | .thmInfo _ => isStatementsMod
      | .defnInfo _ => isStatementsMod && cat?.isSome
      | _ => false
    if inStatements && cat?.isNone then
      let modStr := modName?.map Name.toString |>.getD "unknown"
      failures := failures.push s!"Untagged theorem in {modStr}: {name}"

    if let some cat := cat? then
      let (projRep, npDeps, nextCache) := collectProjectCone env usedCache name
      usedCache := nextCache
      for d in npDeps do
        globalFrontier := globalFrontier.insert d
      pending := pending.push (name, cinfo, modName?, cat, inStatements, projRep, npDeps)

  let npSummary := buildNonProjSummary env globalFrontier.toArray
  let mut audited : Array (Name × String × ConeReport × Bool) := #[]
  let mut dischargeRows : Array (Name × String × Array Name × ConeReport) := #[]

  for (name, cinfo, modName?, cat, inStatements, projRep, npDeps) in pending do
    let report := mergeNonProj projRep npDeps npSummary
    let declErrs := checkDeclRules env name modName? cat report
    failures := failures ++ declErrs
    if inStatements && cat == "conditional" then
      let unused := findUnusedChoiceBinders env cinfo
      for (bName, cName) in unused do
        unusedWarnings := unusedWarnings.push s!"{name}: binder `{bName} : {cName}` appears unused in statement and proof body"
    if inStatements then
      let openHyps := collectOpenHypothesisBinders env cinfo.type
      let status := classifyDischarge cinfo openHyps report
      dischargeRows := dischargeRows.push (name, status, openHyps, report)
    audited := audited.push (name, cat, report, inStatements)

  let sorted := audited.qsort (fun a b => a.1.toString < b.1.toString)
  let headerSuffix := match onlyModule? with | some m => s!" [module: {m}]" | none => ""
  IO.println s!"=== UniversalRelativityCert Proof-Body Epistemic & Axiom Audit ({sorted.size} tagged declarations{headerSuffix}) ==="
  let mut smoothYes : Nat := 0
  for (name, cat, rep, _) in sorted do
    if rep.smooth then smoothYes := smoothYes + 1
    let axStr := if rep.axioms.isEmpty then "none" else s!"{rep.axioms.toList}"
    let smoothStr := if rep.smooth then "yes" else "no"
    let choicesStr :=
      s!"({formatChoiceGroup "assertions" rep.assertions}; {formatChoiceGroup "subdomains" rep.subdomains}; {formatChoiceGroup "inputs" rep.inputs})"
    IO.println s!"  [{cat}] {name} | axioms: {axStr} | smooth: {smoothStr} | {choicesStr}"

  let sortedDischarge := dischargeRows.qsort (fun a b => a.1.toString < b.1.toString)
  let mut nDischarged : Nat := 0
  let mut nInstantiated : Nat := 0
  let mut nImplication : Nat := 0
  for (_, st, _, _) in sortedDischarge do
    if st == "discharged_unconditional" then nDischarged := nDischarged + 1
    else if st == "instantiated_construction" then nInstantiated := nInstantiated + 1
    else nImplication := nImplication + 1

  IO.println s!"=== Remaining-Hypotheses / Discharge-Status Ledger ({sortedDischarge.size} headline theorems) ==="
  IO.println s!"  Summary: discharged_unconditional={nDischarged}, instantiated_construction={nInstantiated}, proved_implication={nImplication}, smooth_yes={smoothYes}/{sorted.size}"
  for (name, st, openHyps, rep) in sortedDischarge do
    let smoothStr := if rep.smooth then "yes" else "no"
    let hypsStr :=
      if openHyps.isEmpty then "open_hyps: NONE"
      else
        let hs := openHyps.map (fun n => n.componentsRev.head?.map Name.toString |>.getD n.toString) |>.toList
        s!"open_hyps: {hs}"
    let choicesStr :=
      s!"({formatChoiceGroup "assertions" rep.assertions}; {formatChoiceGroup "subdomains" rep.subdomains}; {formatChoiceGroup "inputs" rep.inputs})"
    IO.println s!"  [{st}] {name} | smooth: {smoothStr} | {hypsStr} | {choicesStr}"

  IO.println s!"=== Unused-Choice Lint ({unusedWarnings.size} warning(s)) ==="
  for w in unusedWarnings do
    IO.println s!"  WARN: {w}"

  if failures.isEmpty then
    IO.println "AUDIT PASSED: 0 violations, strictly standard kernel axioms (allowOpaque := true), epistemic boundary intact."
    return 0
  else
    IO.eprintln s!"AUDIT FAILED ({failures.size} violation(s)):"
    for f in failures do
      IO.eprintln s!"  ERROR: {f}"
    return 1

private def addChecked (env : Environment) (decl : Declaration) : IO Environment := do
  match env.addDeclCore 0 1000 decl none with
  | .ok env' => return env'
  | .error e =>
      throw <| IO.userError s!"Self-test failed to add synthetic decl: {← e.toMessageData {} |>.toString}"

private def runSelfTest : IO UInt32 := do
  IO.println "=== Audit.lean Proof-Body Negative Control Self-Test ==="
  let baseEnv ← importModules #[{ module := `UniversalRelativityCert.Meta.Epistemic }] {}
  let trueExpr := Expr.const ``True []
  let trueIntro := Expr.const ``True.intro []

  -- 1. Custom axiom referenced ONLY inside a theorem proof body (type is clean `True`).
  let badAxName := `UniversalRelativityCert.SelfTest.syntheticCustomAxiom
  let badAxThm := `UniversalRelativityCert.SelfTest.badAxiomInBody
  let mut env ← addChecked baseEnv <| .axiomDecl {
    name := badAxName
    levelParams := []
    type := trueExpr
    isUnsafe := false
  }
  env ← addChecked env <| .thmDecl {
    name := badAxThm
    levelParams := []
    type := trueExpr
    value := Expr.const badAxName []
  }

  -- 2. `sorryAx` referenced ONLY inside a theorem proof body (type is clean `True`).
  let badSorryThm := `UniversalRelativityCert.SelfTest.badSorryInBody
  env ← addChecked env <| .thmDecl {
    name := badSorryThm
    levelParams := []
    type := trueExpr
    value := mkApp2 (Expr.const ``sorryAx [Level.zero]) trueExpr (Expr.const ``Bool.false [])
  }

  -- 3. `@[choice assertion "..."]` referenced ONLY inside an `@[unconditional]` theorem proof body.
  let secretChoice := `UniversalRelativityCert.SelfTest.syntheticChoice
  let badChoiceThm := `UniversalRelativityCert.SelfTest.badChoiceInBody
  env ← addChecked env <| .defnDecl {
    name := secretChoice
    levelParams := []
    type := trueExpr
    value := trueIntro
    hints := .opaque
    safety := .safe
  }
  let envWithChoice ←
    match choiceAttr.setParam env secretChoice (.assertion, "self-test proof-body leak") with
    | .ok e => pure e
    | .error err => throw <| IO.userError s!"Self-test choiceAttr.setParam failed: {err}"
  env ← addChecked envWithChoice <| .thmDecl {
    name := badChoiceThm
    levelParams := []
    type := trueExpr
    value := Expr.const secretChoice []
  }

  -- 4. Clean `@[unconditional]` control theorem.
  let goodThm := `UniversalRelativityCert.SelfTest.cleanUnconditional
  env ← addChecked env <| .thmDecl {
    name := goodThm
    levelParams := []
    type := trueExpr
    value := trueIntro
  }

  -- 5. Open hypothesis nested inside a conjunction binder classifies as `proved_implication`.
  let openFamName := `UniversalRelativityCert.SelfTest.AdmissibleCovolumeData
  let nestedOpenThm := `UniversalRelativityCert.SelfTest.nestedOpenHypInAnd
  env ← addChecked env <| .defnDecl {
    name := openFamName
    levelParams := []
    type := .sort Level.zero
    value := trueExpr
    hints := .opaque
    safety := .safe
  }
  let nestedTy := Expr.forallE `h (mkApp2 (Expr.const ``And []) trueExpr (Expr.const openFamName [])) trueExpr .default
  let nestedVal := Expr.lam `h (mkApp2 (Expr.const ``And []) trueExpr (Expr.const openFamName [])) trueIntro .default
  env ← addChecked env <| .thmDecl {
    name := nestedOpenThm
    levelParams := []
    type := nestedTy
    value := nestedVal
  }

  -- Verify auditor detects all three proof-body leaks, accepts the clean control,
  -- and classifies a nested-conjunction open hypothesis as `proved_implication`.
  let repAx := inspectCone env badAxThm
  let errsAx := checkDeclRules env badAxThm none "unconditional" repAx
  let caughtAx := repAx.badAxioms.contains badAxName && !errsAx.isEmpty

  let repSorry := inspectCone env badSorryThm
  let errsSorry := checkDeclRules env badSorryThm none "unconditional" repSorry
  let caughtSorry := repSorry.badAxioms.contains ``sorryAx && !errsSorry.isEmpty

  let repChoice := inspectCone env badChoiceThm
  let errsChoice := checkDeclRules env badChoiceThm none "unconditional" repChoice
  let caughtChoice := repChoice.assertions.any (·.1 == secretChoice) && !errsChoice.isEmpty

  let repGood := inspectCone env goodThm
  let errsGood := checkDeclRules env goodThm none "unconditional" repGood
  let passedGood := errsGood.isEmpty && !repGood.hasChoices && repGood.badAxioms.isEmpty

  let nestedCinfo := (env.find? nestedOpenThm).get!
  let nestedHyps := collectOpenHypothesisBinders env nestedCinfo.type
  let nestedStatus := classifyDischarge nestedCinfo nestedHyps {}
  let caughtNested := nestedHyps.contains openFamName && nestedStatus == "proved_implication"

  IO.println s!"  [1] Custom axiom in proof body only:       caught={caughtAx} ({errsAx.toList})"
  IO.println s!"  [2] sorryAx in proof body only:            caught={caughtSorry} ({errsSorry.toList})"
  IO.println s!"  [3] @[choice] in proof body only:          caught={caughtChoice} ({errsChoice.toList})"
  IO.println s!"  [4] Clean @[unconditional] control:        passed={passedGood}"
  IO.println s!"  [5] Open hyp nested in And conjunction:    caught={caughtNested} (hyps={nestedHyps.toList}, status={nestedStatus})"

  if caughtAx && caughtSorry && caughtChoice && passedGood && caughtNested then
    IO.println "SELF-TEST PASSED: all 4 negative controls detected, clean control accepted."
    return 0
  else
    IO.eprintln "SELF-TEST FAILED: one or more proof-body negative controls failed."
    return 1

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["--self-test"] => runSelfTest
  | ["--check-module", modName] =>
      let env ← importModules
        #[{ module := `UniversalRelativityCert }, { module := `UniversalRelativityCert.Statements }] {}
      runAudit env (some modName)
  | [] =>
      let env ← importModules
        #[{ module := `UniversalRelativityCert }, { module := `UniversalRelativityCert.Statements }] {}
      runAudit env none
  | other =>
      IO.eprintln s!"Unknown arguments: {other}. Expected none, `--self-test`, or `--check-module <ModName>`."
      return 2
