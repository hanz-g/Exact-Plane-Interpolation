import EPIPaperIActualInitialWeightIdealVeronese
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-! Exact native global weighted Veronese identities, on the same actual
ideal sheaves and affine cover. This is the ideal-only part of the original
weighted layer proof; no geometric generation or normal-cone claim. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X G : Scheme.{u}}

/-- The local weight ideal inequalities give the actual global
successor inclusion on the same affine cover. -/
theorem actual_native_initial_weight_successor {ι : Type v}
    (I : ℕ → X.IdealSheafData) (t : Γ(X,⊤)) (ν w : ℕ)
    (U : ι → X.affineOpens) (hcover : ⨆ i, (U i).val = ⊤)
    (x : ∀ i, Γ(X,(U i).val))
    (hI : ∀ i w, (I w).ideal (U i) =
      initialWeightIdeal (x i) (X.presheaf.map (U i).val.leTop.op t) ν w) :
    I (w+1) ≤ I w := by
  apply Scheme.IdealSheafData.le_of_iSup_eq_top U hcover
  intro i
  rw [hI i (w+1), hI i w]
  exact initialWeightIdeal_antitone (x i) (X.presheaf.map (U i).val.leTop.op t) ν (Nat.le_succ w)

/-- The global Veronese powers and successors of the actual weighted
ideal sheaves, with K=I ν and the same curve ideal ker j.
The chart condition on ker j is only its actual equation (x,t). -/
theorem actual_native_initial_weight_global_veronese {ι : Type v}
    (j : G ⟶ X) (I : ℕ → X.IdealSheafData) (t : Γ(X,⊤)) (ν m : ℕ)
    (hν : 0 < ν) (U : ι → X.affineOpens) (hcover : ⨆ i, (U i).val = ⊤)
    (x : ∀ i, Γ(X,(U i).val))
    (hI : ∀ i w, (I w).ideal (U i) =
      initialWeightIdeal (x i) (X.presheaf.map (U i).val.leTop.op t) ν w)
    (hJ : ∀ i, j.ker.ideal (U i) =
      Ideal.span ({x i, X.presheaf.map (U i).val.leTop.op t} : Set Γ(X,(U i).val))) :
    I 1 = j.ker ∧ I (ν*m) = (I ν)^m ∧ I (ν*m+1) = j.ker * (I ν)^m := by
  have hK (i : ι) : (I ν).ideal (U i) = Ideal.span
      ({x i,(X.presheaf.map (U i).val.leTop.op t)^ν} : Set Γ(X,(U i).val)) := by
    rw [hI i ν]
    simpa only [Nat.mul_one,pow_one] using
      initialWeightIdeal_block_power_eq (x i) (X.presheaf.map (U i).val.leTop.op t) ν 1
  refine ⟨?_,?_,?_⟩
  · apply Scheme.IdealSheafData.ext_of_iSup_eq_top U hcover
    intro i
    rw [hI i 1,hJ i]
    simpa only [Nat.mul_zero,Nat.zero_add,pow_zero,mul_one] using
      initialWeightIdeal_block_next_eq (x i) (X.presheaf.map (U i).val.leTop.op t) ν 0 hν
  · apply Scheme.IdealSheafData.ext_of_iSup_eq_top U hcover
    intro i
    change (I (ν*m)).ideal (U i) = ((I ν).ideal (U i))^m
    rw [hI i (ν*m),hK i]
    exact initialWeightIdeal_block_power_eq (x i) (X.presheaf.map (U i).val.leTop.op t) ν m
  · apply Scheme.IdealSheafData.ext_of_iSup_eq_top U hcover
    intro i
    change (I (ν*m+1)).ideal (U i) = j.ker.ideal (U i) * ((I ν).ideal (U i))^m
    rw [hI i (ν*m+1),hJ i,hK i]
    exact initialWeightIdeal_block_next_eq (x i) (X.presheaf.map (U i).val.leTop.op t) ν m hν

end
end EPIPaperI.ActualInitialWeightIdeals
