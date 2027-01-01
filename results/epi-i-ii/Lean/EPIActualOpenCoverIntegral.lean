import Mathlib.AlgebraicGeometry.Properties

/-! A genuine affine-cover integrality detector using one actual
nonempty reference chart and actual intersections with it. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace EPI.ActualOpenCoverIntegral
universe u

theorem integral_of_reference_open_cover {X : Scheme.{u}} (C : X.OpenCover)
    (hInt : ∀ i : C.I₀, Nonempty (C.X i) → IsIntegral (C.X i))
    (j : C.I₀) (hj : Nonempty (C.X j))
    (hMeet : ∀ i : C.I₀, Nonempty (C.X i) →
      ∃ z : C.X i, C.f i z ∈ (C.f j).opensRange) : IsIntegral X := by
  let _ : IsIntegral (C.X j) := hInt j hj
  let A := Set.range (C.f j)
  have hD (i : C.I₀) : Set.range (C.f i) ⊆ closure A := by
    rintro _ ⟨z,rfl⟩
    let _ : IsIntegral (C.X i) := hInt i ⟨z⟩
    let V := C.f i ⁻¹ᵁ (C.f j).opensRange
    obtain ⟨w,hw⟩ := hMeet i ⟨z⟩
    have hV : Dense (V : Set (C.X i)) :=
      V.isOpen.dense ⟨w,(Scheme.Hom.mem_preimage (C.f i)).mpr hw⟩
    have hIncl : (V : Set (C.X i)) ⊆ (C.f i) ⁻¹' closure A := by
      intro t ht
      exact subset_closure (Scheme.Hom.mem_opensRange.mp
        ((Scheme.Hom.mem_preimage (C.f i)).mp ht))
    have hz : z ∈ closure (V : Set (C.X i)) := hV.closure_eq.symm ▸ Set.mem_univ z
    exact closure_minimal hIncl (isClosed_closure.preimage (C.f i).continuous) hz
  have hTop : closure A = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,z,hz⟩ := C.exists_eq x
    exact hD i ⟨z,hz⟩
  have hA : IsIrreducible A := by
    simpa only [Set.image_univ] using (IrreducibleSpace.isIrreducible_univ (C.X j)).image
      (fun z : C.X j => C.f j z) (C.f j).continuous.continuousOn
  have hI : IsIrreducible (Set.univ : Set X) := hTop ▸ hA.closure
  let _ : IrreducibleSpace X :=
    { isPreirreducible_univ := hI.isPreirreducible
      toNonempty := ⟨C.f j (Classical.choice hj)⟩ }
  let _ : ∀ i : C.I₀, IsReduced (C.X i) := by
    intro i
    by_cases hi : Nonempty (C.X i)
    · let _ : IsIntegral (C.X i) := hInt i hi
      infer_instance
    · let _ : ∀ x : C.X i, _root_.IsReduced ((C.X i).presheaf.stalk x) :=
        fun x => (hi ⟨x⟩).elim
      exact isReduced_of_isReduced_stalk _
  let _ : IsReduced X := IsReduced.of_openCover X C
  exact isIntegral_of_irreducibleSpace_of_isReduced X

end EPI.ActualOpenCoverIntegral
