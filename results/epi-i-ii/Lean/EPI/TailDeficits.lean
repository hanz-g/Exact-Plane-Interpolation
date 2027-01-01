import EPI.TailBudgets

/-! Split the total deficit and close the integer inequalities (11.2) from (12.6). -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b j : ℤ} {z : ℝ}
variable {L : ℝ}

theorem fast_split (g : Size d m a b L) (h : Speed d m a b L z) :
    0 < fast d m a (floorSum b z) ∧ fast d m a (floorSum b z) < a ∧
      fast d m a (floorSum b z) < δ d m a b ∧
      δ d m a b < ts d m a b + fast d m a (floorSum b z) := by
  have f := fast_bounds g h
  have t := g.total
  have a0 := g.fastRange
  have p := g.scale
  have k := g.slowDegree
  have r : 0 < (fast d m a (floorSum b z):ℝ) ∧ (fast d m a (floorSum b z):ℝ) < a ∧
      (fast d m a (floorSum b z):ℝ) < δ d m a b ∧
      (δ d m a b:ℝ) < ts d m a b + (fast d m a (floorSum b z):ℝ) := by
    unfold lower upper at f
    split_ifs at f <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith
  exact_mod_cast r

theorem final_budgets (g : Size d m a b L) (h : Speed d m a b L z) :
    Sufficient d m a b (floorSum b z) := by
  have x := g.scale
  have i := g.fastRange
  have l := g.slowRange
  have t := g.fastDegree
  have k := g.slowDegree
  have y : a+3 ≤ tf d m a b ∧ 2*ts d m a b < b := by
    exact_mod_cast (show (a:ℝ)+3 ≤ tf d m a b ∧ 2*(ts d m a b:ℝ) < b by
      constructor <;> linarith)
  have r := fast_split g h
  have u := EPI.Tail.split d m a b (floorSum b z)
  refine ⟨y.1,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega

end
end EPI.Tail
