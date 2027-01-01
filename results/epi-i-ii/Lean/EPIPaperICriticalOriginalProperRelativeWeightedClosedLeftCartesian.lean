import EPIPaperICriticalOriginalProperRelativeWeightedClosedSupport

/-! The whole weighted closed subscheme factors through the genuine
Cartesian left arm. Its scheme-theoretic pullback to that arm is the
same complete closed subscheme, with the actual inclusion read back.
The support argument is used only to construct the factor; the
scheme-theoretic identification is a proved pullback. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalOriginalProperRelativeWeightedClosedLeftCartesian
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwoOpenOverlap
open EPIPaperI.CriticalProperRelativeBaseCover
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_actual_proper_relative_left_isOpenImmersion (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    IsOpenImmersion (originalRelativeTwoOpenLeft p hp) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (originalRelativeTwoOpen_left_cartesian p hp) (properBaseLeft_openImmersion k)

theorem original_actual_proper_relative_left_opensRange (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    let _ : IsOpenImmersion (originalRelativeTwoOpenLeft p hp) :=
      original_actual_proper_relative_left_isOpenImmersion p hp
    (originalRelativeTwoOpenLeft p hp).opensRange = actualXZeroPreimageOnProperRelative p hp := by
  let _ : IsOpenImmersion (originalRelativeTwoOpenLeft p hp) :=
    original_actual_proper_relative_left_isOpenImmersion p hp
  let d := originalRelativeTwoOpenRelativeData p hp
  let _ : IsOpenImmersion (xZeroParameterization (Base k)) :=
    xZeroParameterization_isOpenImmersion (Base k)
  have hU : (xZeroParameterization (Base k)).opensRange = XZeroOpen (Base k) := by
    let U := XZeroOpen (Base k)
    let e := projectiveXZeroAffineIso (Base k)
    have he : e.hom ≫ U.ι = xZeroParameterization (Base k) :=
      projectiveXZeroAffineIso_hom_over_actual_plane (Base k)
    apply TopologicalSpace.Opens.ext
    change Set.range (xZeroParameterization (Base k)) = (U : Set (OriginalProperPlane k))
    exact (congrArg (fun f : AffinePlane (Base k) ⟶ OriginalProperPlane k => Set.range f) he.symm).trans
      (congrArg (fun V : (OriginalProperPlane k).Opens => (V : Set (OriginalProperPlane k)))
        ((Scheme.Hom.opensRange_comp_of_isIso e.hom U.ι).trans (Scheme.Opens.opensRange_ι U)))
  have h := d.toBase_preimage_eq_opensRange_ι WalkingSpan.left
  change (originalRelativeTwoOpenProjection p hp) ⁻¹ᵁ
    (xZeroParameterization (Base k)).opensRange =
    (originalRelativeTwoOpenLeft p hp).opensRange at h
  rw [hU] at h
  exact h.symm

private theorem original_full_DVR_weighted_closed_range_subset_left (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    Set.range (actualWeightedOnProperRelative p hp n).subschemeι ⊆
      Set.range (originalRelativeTwoOpenLeft p hp) := by
  let J := actualWeightedOnProperRelative p hp n
  let _ : IsOpenImmersion (originalRelativeTwoOpenLeft p hp) :=
    original_actual_proper_relative_left_isOpenImmersion p hp
  change Set.range J.subschemeι ⊆
    ((originalRelativeTwoOpenLeft p hp).opensRange : Set (originalRelativeTwoOpenGlued p hp))
  rw [original_actual_proper_relative_left_opensRange p hp]
  rintro _ ⟨z, rfl⟩
  change z ∈ J.subschemeι ⁻¹ᵁ actualXZeroPreimageOnProperRelative p hp
  rw [original_proper_full_DVR_weighted_closed_preimage_X0_top p hp n]
  trivial

def original_actual_weighted_closed_to_left (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    (actualWeightedOnProperRelative p hp n).subscheme ⟶ ActualRelativeRees p :=
  let _ : IsOpenImmersion (originalRelativeTwoOpenLeft p hp) :=
    original_actual_proper_relative_left_isOpenImmersion p hp
  IsOpenImmersion.lift (originalRelativeTwoOpenLeft p hp) (actualWeightedOnProperRelative p hp n).subschemeι
    (original_full_DVR_weighted_closed_range_subset_left p hp n)

theorem original_actual_weighted_closed_to_left_comp (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    original_actual_weighted_closed_to_left p hp n ≫ originalRelativeTwoOpenLeft p hp =
      (actualWeightedOnProperRelative p hp n).subschemeι := by
  let _ : IsOpenImmersion (originalRelativeTwoOpenLeft p hp) :=
    original_actual_proper_relative_left_isOpenImmersion p hp
  exact IsOpenImmersion.lift_fac _ _ _

theorem original_actual_weighted_closed_left_pullback (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    IsPullback (original_actual_weighted_closed_to_left p hp n)
      (𝟙 (actualWeightedOnProperRelative p hp n).subscheme)
      (originalRelativeTwoOpenLeft p hp) (actualWeightedOnProperRelative p hp n).subschemeι := by
  let _ : IsOpenImmersion (originalRelativeTwoOpenLeft p hp) :=
    original_actual_proper_relative_left_isOpenImmersion p hp
  refine IsPullback.of_vert_isIso_mono ⟨?_⟩
  exact (original_actual_weighted_closed_to_left_comp p hp n).trans (Category.id_comp _).symm

def original_actual_weighted_left_closed_iso (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    ((actualWeightedOnProperRelative p hp n).comap (originalRelativeTwoOpenLeft p hp)).subscheme ≅
      (actualWeightedOnProperRelative p hp n).subscheme :=
  (actualWeightedOnProperRelative p hp n).comapIso (originalRelativeTwoOpenLeft p hp) ≪≫
    (original_actual_weighted_closed_left_pullback p hp n).isoPullback.symm

theorem original_actual_weighted_left_closed_iso_hom_comp (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    (original_actual_weighted_left_closed_iso p hp n).hom ≫ original_actual_weighted_closed_to_left p hp n =
      ((actualWeightedOnProperRelative p hp n).comap (originalRelativeTwoOpenLeft p hp)).subschemeι := by
  let J := actualWeightedOnProperRelative p hp n
  let j := originalRelativeTwoOpenLeft p hp
  let h := original_actual_weighted_closed_left_pullback p hp n
  change ((J.comapIso j).hom ≫ h.isoPullback.inv) ≫
    original_actual_weighted_closed_to_left p hp n = (J.comap j).subschemeι
  rw [Category.assoc, h.isoPullback_inv_fst]
  exact J.comapIso_hom_fst j

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedClosedLeftCartesian
