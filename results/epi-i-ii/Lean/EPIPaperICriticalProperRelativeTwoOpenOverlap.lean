import EPIPaperICriticalProperRelativeWeightedPullback
import EPIPaperICriticalActualRelativeReesSecondOffCenter

/-! Identify the actual overlap of X₀ and the complement of the ten
global projective marks. The existing affine Rees complement isomorphism
is then on precisely this open, both over the DVR and mod t². -/
namespace EPIPaperI.CriticalProperRelativeTwoOpenOverlap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeProjectiveMarks
open EPIPaperI.CriticalProperRelativeWeightedPullback
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesOffCenterArm
open EPIPaperI.CriticalActualRelativeReesSecondOffCenter
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable {k : Type u} [Field k]

abbrev OriginalProperPlane (k : Type u) [Field k] := Proj (planeGrading (Base k))

def originalProjectiveCenter (p : Marks k) : (OriginalProperPlane k).IdealSheafData :=
  originalProjectiveWeightedBase p (fun _ ↦ 1)

abbrev originalProjectiveComplement (p : Marks k) : (OriginalProperPlane k).Opens :=
  (originalProjectiveCenter p).support.compl

theorem original_projective_mark_support_in_actual_X0 (p : Marks k) (i : Fin 10) :
    ((originalProjectiveMark p i).ker.support : Set (OriginalProperPlane k)) ⊆
      (XZeroOpen (Base k) : Set (OriginalProperPlane k)) := by
  let f := originalProjectiveMark p i
  let _ : IsClosedImmersion f := original_projective_mark_isClosedImmersion p i
  have hclosed : IsClosed (Set.range f) := f.isClosedEmbedding.isClosed_range
  change (f.ker.support : Set (OriginalProperPlane k)) ⊆ _
  rw [f.support_ker, hclosed.closure_eq]
  rintro _ ⟨x, rfl⟩
  change xZeroParameterization (Base k) (originalAffineMark p i x) ∈ XZeroOpen (Base k)
  exact (top_le_xZeroParameterization_preimage (Base k)) (Set.mem_univ _)

theorem original_projective_weighted_support_in_actual_X0 (p : Marks k) (n : Fin 10 → ℕ) :
    ((originalProjectiveWeightedBase p n).support : Set (OriginalProperPlane k)) ⊆
      (XZeroOpen (Base k) : Set (OriginalProperPlane k)) := by
  classical
  have hpow (i : Fin 10) :
      (((originalProjectiveMark p i).ker ^ n i).support : Set (OriginalProperPlane k)) ⊆
        (XZeroOpen (Base k) : Set (OriginalProperPlane k)) := by
    by_cases h : n i = 0
    · simp [h, Scheme.IdealSheafData.support_top]
    · rw [Scheme.IdealSheafData.support_pow _ _ h]
      exact original_projective_mark_support_in_actual_X0 p i
  have aux (s : Finset (Fin 10)) :
      (((∏ i ∈ s, (originalProjectiveMark p i).ker ^ n i)).support :
        Set (OriginalProperPlane k)) ⊆ (XZeroOpen (Base k) : Set (OriginalProperPlane k)) := by
    induction s using Finset.induction_on with
    | empty => simp [Scheme.IdealSheafData.support_top]
    | insert i s hi hs =>
      rw [Finset.prod_insert hi, Scheme.IdealSheafData.support_mul]
      intro x h
      change x ∈ ((originalProjectiveMark p i).ker ^ n i).support ∨
        x ∈ ((∏ a ∈ s, (originalProjectiveMark p a).ker ^ n a)).support at h
      exact h.elim
        (fun hi' ↦ hpow i (show x ∈
          (((originalProjectiveMark p i).ker ^ n i).support : Set (OriginalProperPlane k)) from hi'))
        (fun h' ↦ hs h')
  exact aux Finset.univ

theorem original_projective_two_opens_cover (p : Marks k) :
    XZeroOpen (Base k) ⊔ originalProjectiveComplement p = ⊤ := by
  apply le_antisymm le_top
  intro x _
  by_cases h : x ∈ (originalProjectiveCenter p).support
  · exact Opens.mem_sup.mpr (.inl (original_projective_weighted_support_in_actual_X0 p (fun _ ↦ 1) h))
  · exact Opens.mem_sup.mpr (.inr h)

theorem original_projective_complement_on_actual_X0
    (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    xZeroParameterization (Base k) ⁻¹ᵁ originalProjectiveComplement p =
      relativeCenterComplement p := by
  let j := xZeroParameterization (Base k)
  let B := CommRingCat.of (Plane k)
  let e := (Scheme.ΓSpecIso B).inv
  let I := originalProjectiveCenter p
  let J : (AffinePlane (Base k)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop ((center p).map e.hom)
  have hJ : I.comap j = J := by
    refine (original_projective_weighted_base_on_same_X0 p (fun _ ↦ 1)).trans ?_
    change Scheme.IdealSheafData.ofIdealTop
      ((∏ i : Fin 10, (mark p i) ^ 1).map e.hom) =
      Scheme.IdealSheafData.ofIdealTop ((center p).map e.hom)
    rw [center_product p hp]
    simp only [pow_one]
  have hcomap : ((I.comap j).support : Set (AffinePlane (Base k))) =
      j ⁻¹' (I.support : Set (OriginalProperPlane k)) :=
    congrArg (fun W : Closeds (AffinePlane (Base k)) ↦ (W : Set (AffinePlane (Base k))))
      (Scheme.IdealSheafData.support_comap I j)
  have hc : ((center p).map e.hom).comap e.hom = center p :=
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso e)
  have hz : (J.support : Set (AffinePlane (Base k))) =
      PrimeSpectrum.zeroLocus (center p : Set (Plane k)) := by
    change (Spec B).zeroLocus (U := ⊤) ((center p).map e.hom) = _
    exact (AlgebraicGeometry.Spec_zeroLocus (R := B) (((center p).map e.hom) :
      Set Γ(Spec B, ⊤))).trans
      (congrArg PrimeSpectrum.zeroLocus (congrArg (fun K : Ideal (Plane k) ↦ (K : Set (Plane k))) hc))
  have hs : j ⁻¹' (I.support : Set (OriginalProperPlane k)) =
      PrimeSpectrum.zeroLocus (center p : Set (Plane k)) :=
    hcomap.symm.trans ((congrArg (fun K : (AffinePlane (Base k)).IdealSheafData ↦
      (K.support : Set (AffinePlane (Base k)))) hJ).trans hz)
  ext x
  change x ∉ (j ⁻¹' (I.support : Set (OriginalProperPlane k))) ↔ x ∈ relativeCenterComplement p
  rw [hs]
  exact (relative_center_complement_membership p x).symm

theorem original_full_DVR_actual_overlap_isIso
    (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    IsIso (morphismRestrict (projection p)
      (xZeroParameterization (Base k) ⁻¹ᵁ originalProjectiveComplement p)) := by
  rw [original_projective_complement_on_actual_X0 p hp]
  exact original_relative_rees_off_center_isIso p

theorem original_second_actual_overlap_isIso
    (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    IsIso (morphismRestrict (originalRelativeProjectionSecond p)
      ((originalPlaneSecondForget k ≫ xZeroParameterization (Base k)) ⁻¹ᵁ
        originalProjectiveComplement p)) := by
  rw [Scheme.Hom.comp_preimage, original_projective_complement_on_actual_X0 p hp]
  exact original_relative_projection_second_off_center_isIso p

end
end EPIPaperI.CriticalProperRelativeTwoOpenOverlap
