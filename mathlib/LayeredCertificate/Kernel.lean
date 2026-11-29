import Lean.Elab.Tactic

open Lean Elab Tactic

/-- Submit Boolean reflexivity (`Eq.refl true`) directly to the Lean kernel,
    avoiding redundant elaborator reduction of large integer certificates. -/
elab "layered_kernel_true" : tactic => do
  let proof := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  (← getMainGoal).assign proof
