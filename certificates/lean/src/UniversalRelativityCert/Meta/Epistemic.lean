import Lean

/-!
# Epistemic Classification Attributes for `UniversalRelativityCert`

**Proved:** Defines the Lean 4 tag and parametric attributes (`@[unconditional]`,
`@[conditional]`, `@[choice (assertion|subdomain|input) "reason"]`, plus legacy aliases
`@[derived]`, `@[comparison]`, and `@[extra_input "reason"]`) enforced by
`scripts/Audit.lean` (`lake test`) over full proof bodies (`allowOpaque := true`).

**Intuition:** Separates proof integrity (strictly standard kernel axioms) from explanatory
strength (minimizing each target's typed variation surface `𝒱(T) = (A_T, S_T, I_T)`).
-/

namespace UniversalRelativityCert.Meta

open Lean

/-- Classification of an entry in a target's variation surface `𝒱(T) = (A_T, S_T, I_T)`. -/
inductive ChoiceKind where
  | assertion
  | subdomain
  | input
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Canonical lowercase string name for a `ChoiceKind`. -/
def ChoiceKind.toString : ChoiceKind → String
  | .assertion => "assertion"
  | .subdomain => "subdomain"
  | .input => "input"

instance : ToString ChoiceKind := ⟨ChoiceKind.toString⟩

/-- Marks an unconditional theorem verified with strictly standard kernel axioms across its
full proof body and an empty variation surface (`𝒱 = ∅`, zero transitive `@[choice]` deps). -/
initialize unconditionalAttr : TagAttribute ←
  registerTagAttribute `unconditional
    "Unconditional theorem with strictly standard axioms and empty variation surface (𝒱 = ∅)."

/-- Marks a declaration derived strictly from the founding datum and standard mathematics,
with no `@[choice]`/`@[extra_input]`, `@[conditional]`, or `@[comparison]` dependencies.
Backward-compatible alias for the unconditional tier. -/
initialize derivedAttr : TagAttribute ←
  registerTagAttribute `derived
    "Derived strictly from the founding datum and standard mathematics (legacy unconditional alias)."

/-- Marks a declaration that depends on one or more explicit `@[choice]` or `@[extra_input]`
hypotheses, subdomain restrictions, or input parameters. -/
initialize conditionalAttr : TagAttribute ←
  registerTagAttribute `conditional
    "Conditional on explicit @[choice] / @[extra_input] assertions, subdomains, or inputs."

/-- Marks a declaration relating the intrinsic construction to an external model. -/
initialize comparisonAttr : TagAttribute ←
  registerTagAttribute `comparison
    "Comparison with an independently supplied mathematical or physical model."

syntax (name := choice) "choice" ppSpace ident (ppSpace str)? : attr

/-- Marks an explicit entry in the variation surface `𝒱(T) = (A_T, S_T, I_T)` with kind
`assertion`, `subdomain`, or `input` and a human-readable reason string. -/
initialize choiceAttr : ParametricAttribute (ChoiceKind × String) ←
  registerParametricAttribute {
    name := `choice
    descr := "Typed variation-surface entry: @[choice (assertion|subdomain|input) \"reason\"]."
    getParam := fun _ stx => do
      let parseKind (id : TSyntax `ident) : AttrM ChoiceKind :=
        match id.getId with
        | `assertion => return .assertion
        | `subdomain => return .subdomain
        | `input => return .input
        | other =>
            throwErrorAt id
              "expected choice kind `assertion`, `subdomain`, or `input`, got `{other}`"
      match stx with
      | `(attr| choice $k:ident $s:str) => return (← parseKind k, s.getString)
      | `(attr| choice $k:ident) => return (← parseKind k, "(no reason specified)")
      | _ =>
          throwError "expected `@[choice (assertion|subdomain|input) \"reason\"]`"
  }

syntax (name := extra_input) "extra_input" (ppSpace str)? : attr

/-- Legacy alias for `@[choice input "reason"]` marking an explicit un-derived input,
choice, or subdomain restriction. -/
initialize extraInputAttr : ParametricAttribute String ←
  registerParametricAttribute {
    name := `extra_input
    descr := "Legacy alias for @[choice input \"reason\"]."
    getParam := fun _ stx => do
      match stx with
      | `(attr| extra_input $s:str) => return s.getString
      | `(attr| extra_input) => return "(no reason specified)"
      | _ => throwError "expected `@[extra_input \"reason\"]` or `@[extra_input]`"
  }

end UniversalRelativityCert.Meta
