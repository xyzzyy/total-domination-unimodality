import Lean.Elab.Tactic

open Lean Elab Tactic

/-- Submit Boolean reflexivity directly to the kernel.
    The kernel checks that the closed Boolean expression reduces to true. -/
elab "ring_kernel_true" : tactic => do
  let proof := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  (← getMainGoal).assign proof
