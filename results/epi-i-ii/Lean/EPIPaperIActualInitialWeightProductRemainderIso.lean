import EPIPaperIActualInitialWeightGlobalVeronese
import EPIPaperIActualInitialWeightPulledReesSymmetric
import EPIPaperIActualInitialWeightLayerShiftTransport

/-! Exact actual product quotient to weighted remainder quotient via
dependent substitution of the two actual Veronese ideal equalities.
No new dependent cokernel map is constructed and no independent
geometric parameter is chosen. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits RingTheory.Sequence
open EPIPaperI.ActualInitialWeightRees
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X G : Scheme.{u}}

theorem actual_native_initial_weight_product_remainder_iso {ι : Type v}
    (j : G ⟶ X) (I : ℕ → X.IdealSheafData) (t : Γ(X,⊤))
    (ν m r : ℕ) (hr : r < ν) (U : ι → X.affineOpens)
    (hcover : ⨆ i, (U i).val = ⊤) (x : ∀ i, Γ(X,(U i).val))
    (hI : ∀ i w, (I w).ideal (U i) =
      initialWeightIdeal (x i) (X.presheaf.map (U i).val.leTop.op t) ν w)
    (hJ : ∀ i, j.ker.ideal (U i) =
      Ideal.span ({x i,X.presheaf.map (U i).val.leTop.op t} : Set Γ(X,(U i).val)))
    (hreg : ∀ i, IsWeaklyRegular Γ(X,(U i).val)
      [x i,X.presheaf.map (U i).val.leTop.op t])
    (hB : I (ν*m+r+1) ≤ I (ν*m+r)) :
    NativeWeightLayerShiftReadback ((I ν)^m) (j.ker*(I ν)^m)
      (I (ν*m+r)) (I (ν*m+r+1)) (nativeIdealProductLE j (I ν) m) hB t r := by
  let hA := actual_native_initial_weight_successor I t ν (ν*m) U hcover x hI
  obtain ⟨_,hpow,hnext⟩ := actual_native_initial_weight_global_veronese j I t ν m
    ((Nat.zero_le r).trans_lt hr) U hcover x hI hJ
  have hS : NativeWeightLayerShiftReadback (I (ν*m)) (I (ν*m+1))
      (I (ν*m+r)) (I (ν*m+r+1)) hA hB t r :=
    actual_native_initial_weight_remainder_shift_iso I t ν m r hr U hcover x hI hreg hA hB
  exact nativeWeightLayerShiftReadback_congr_source
    (I (ν*m)) (I (ν*m+1)) ((I ν)^m) (j.ker*(I ν)^m)
    (I (ν*m+r)) (I (ν*m+r+1)) hA (nativeIdealProductLE j (I ν) m) hB
    t r hpow hnext hS

end
end EPIPaperI.ActualInitialWeightIdeals
