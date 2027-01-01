import EPIPaperIActualInitialWeightIdealLayerCriterion

/-! One global multiplication map, read on all opens. It is an isomorphism on the remainder layer of each block. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits RingTheory.Sequence
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X : Scheme.{u}} {ι : Type v} {A B A' B' : X.IdealSheafData}

variable (hA : A' ≤ A) (hB : B' ≤ B) (t : Γ(X,⊤)) (r : ℕ)


theorem actual_native_initial_weight_remainder_shift_iso
    (I : ℕ → X.IdealSheafData) (t : Γ(X,⊤))
    (ν m r : ℕ) (hr : r < ν) (U : ι → X.affineOpens)
    (hcover : ⨆ i, (U i).val = ⊤) (x : ∀ i, Γ(X,(U i).val))
    (hI : ∀ i w, (I w).ideal (U i) =
      initialWeightIdeal (x i) (X.presheaf.map (U i).val.leTop.op t) ν w)
    (hreg : ∀ i, IsWeaklyRegular Γ(X,(U i).val) [x i,X.presheaf.map (U i).val.leTop.op t])
    (hA : I (ν*m+1) ≤ I (ν*m)) (hB : I (ν*m+r+1) ≤ I (ν*m+r)) :
    ∃ e : modLayer hA ≅ modLayer hB, Reads hA hB t r e.hom := by
  have f (i) : ∀ y ∈ (I (ν*m)).ideal (U i),
      scalarAt t r (U i).val * y ∈ (I (ν*m+r)).ideal (U i) := by
    rw [hI,hI]
    exact fun y q => weight_t (x i) _ r q
  have k (i) (y : Γ(X,(U i).val)) :
      scalarAt t r (U i).val * y ∈ (I (ν*m+r+1)).ideal (U i) ↔
        y ∈ (I (ν*m+1)).ideal (U i) := by
    rw [hI,hI]
    exact initialWeightIdeal_remainder_shift_mem_iff (x i) _ ν m r hr (hreg i) y
  obtain ⟨φ,p⟩ := layer_map hA hB t r U hcover f (fun i y => (k i y).mpr)
  have v : IsIso φ := by
    apply Hom.isIso_of_bijective_app φ (U:=fun i => (U i).val) (fun i => (U i).property) hcover
    intro i
    refine ⟨p.injective (U i) (f i) (fun y => (k i y).mp),p.surjective (U i) (f i) ?_⟩
    intro y hy
    rw [hI] at hy
    rw [hI,hI]
    exact initialWeightIdeal_remainder_shift_lift (x i) _ ν m r hr y hy
  exact ⟨asIso φ,p⟩

end
end EPIPaperI.ActualInitialWeightIdeals
