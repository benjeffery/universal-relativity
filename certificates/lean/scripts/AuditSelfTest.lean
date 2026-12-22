import UniversalRelativityCert.Meta.Epistemic

/-!
# Standalone Negative-Control Fixture for `scripts/Audit.lean`

This file lives outside `lean/src/` and outside `UniversalRelativityCert.lean` so it never
pollutes the production library. It exhibits the two synthetic proof-body leaks that
the pre-fix `cinfo.value?` (`allowOpaque := false`) auditor missed and that the
current `allowOpaque := true` auditor catches (exercised directly by
`lake exe Audit --self-test`):

1. `badAxiomInBody` — statement type is clean `True`, while its proof body references
   a custom axiom `syntheticCustomAxiom`.
2. `badChoiceInBody` — statement type is clean `True`, while its proof body references
   a `@[choice assertion "..."]` constant `syntheticChoice`.
-/

namespace UniversalRelativityCert.SelfTest

/-- Synthetic custom axiom used solely to verify proof-body axiom detection. -/
axiom syntheticCustomAxiom : True

/-- Negative control 1: clean type `True`, custom axiom leak ONLY inside proof body. -/
@[unconditional]
theorem badAxiomInBody : True :=
  syntheticCustomAxiom

/-- Synthetic `@[choice assertion]` constant used solely to verify proof-body choice detection. -/
@[choice assertion "synthetic self-test assertion hidden inside proof body"]
def syntheticChoice : True :=
  True.intro

/-- Negative control 2: clean type `True`, `@[choice]` leak ONLY inside proof body. -/
@[unconditional]
theorem badChoiceInBody : True :=
  syntheticChoice

end UniversalRelativityCert.SelfTest
