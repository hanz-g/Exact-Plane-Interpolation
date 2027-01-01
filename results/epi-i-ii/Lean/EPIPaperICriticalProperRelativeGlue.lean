import EPIPaperICriticalProperRelativeBaseCover

/-! Glue the actual full-DVR ten-marked affine Rees and original off-mark
identity. The overlap projection is the already identified off-center iso. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalProperRelativeGlue

open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalProperRelativeTwoOpenOverlap
open EPIPaperI.CriticalProperRelativeBaseCover

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev ActualRelativeRees (p : Marks k) : Scheme.{u} :=
  Proj (reesAlgebra.grade (center p))

abbrev sourceOverlap (p : Marks k) : (ActualRelativeRees p).Opens :=
  projection p ⁻¹ᵁ properBaseOverlap p

abbrev overlapProjection (p : Marks k) :
    (sourceOverlap p).toScheme ⟶ (properBaseOverlap p).toScheme :=
  morphismRestrict (projection p) (properBaseOverlap p)

abbrev sourceOverlapLeft (p : Marks k) :
    (sourceOverlap p).toScheme ⟶ ActualRelativeRees p :=
  Scheme.Opens.ι (sourceOverlap p)

abbrev sourceOverlapRight (p : Marks k) :
    (sourceOverlap p).toScheme ⟶ (originalProjectiveComplement p).toScheme :=
  overlapProjection p ≫ baseOverlapRight p

theorem sourceOverlapLeft_isPullback (p : Marks k) :
    IsPullback (overlapProjection p) (sourceOverlapLeft p) (baseOverlapLeft p)
      (projection p) :=
  isPullback_morphismRestrict (projection p) (properBaseOverlap p)

theorem sourceOverlapRight_isPullback (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    IsPullback (overlapProjection p) (sourceOverlapRight p) (baseOverlapRight p)
      (𝟙 (originalProjectiveComplement p).toScheme) := by
  let _ : IsIso (overlapProjection p) := original_full_DVR_actual_overlap_isIso p hp
  exact IsPullback.of_horiz_isIso ⟨(Category.comp_id (sourceOverlapRight p)).symm⟩

abbrev properSourceSpan (p : Marks k) :
    WalkingSpan ⥤ Scheme.{u} :=
  span (sourceOverlapLeft p) (sourceOverlapRight p)

private def properSourceNat (p : Marks k) :
    properSourceSpan p ⟶ properBaseSpan p :=
  spanHomMk (overlapProjection p) (projection p)
    (𝟙 (originalProjectiveComplement p).toScheme) (sourceOverlapLeft_isPullback p).w.symm
    (by exact Category.comp_id (sourceOverlapRight p))

private theorem properSourceNat_equifibered (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    (properSourceNat p).Equifibered := by
  intro i j t
  change WalkingSpan.Hom i j at t
  cases t with
  | id i =>
    let F := properSourceSpan p
    let G := properBaseSpan p
    let q : F.obj i ⟶ G.obj i := (properSourceNat p).app i
    change IsPullback (F.map (𝟙 i)) q q (G.map (𝟙 i))
    have eF : F.map (𝟙 i) = 𝟙 (F.obj i) := F.map_id i
    have eG : G.map (𝟙 i) = 𝟙 (G.obj i) := G.map_id i
    have hc : IsPullback (𝟙 (F.obj i)) q q (𝟙 (G.obj i)) :=
      IsPullback.of_id_fst
    exact Eq.mpr (congrArg₂
      (fun (u : F.obj i ⟶ F.obj i) (v : G.obj i ⟶ G.obj i) => IsPullback u q q v)
      eF eG) hc
  | init n =>
    cases n
    · exact (sourceOverlapLeft_isPullback p).flip
    · exact (sourceOverlapRight_isPullback p hp).flip

/-- The actual relative gluing datum, with no user-supplied Cartier/π square. -/
def originalRelativeTwoOpenRelativeData (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    (properSpanOpenCover p).RelativeGluingData where
  functor := properSourceSpan p
  natTrans := by
    change properSourceSpan p ⟶ properBaseSpan p
    exact properSourceNat p
  equifibered := by
    change (properSourceNat p).Equifibered
    exact properSourceNat_equifibered p hp

abbrev originalRelativeTwoOpenGlued (p : Marks k) (hp : Function.Injective (centralMarks p)) :=
  (originalRelativeTwoOpenRelativeData p hp).glued

abbrev originalRelativeTwoOpenProjection (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    originalRelativeTwoOpenGlued p hp ⟶ OriginalProperPlane k :=
  (originalRelativeTwoOpenRelativeData p hp).toBase

abbrev originalRelativeTwoOpenLeft (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    ActualRelativeRees p ⟶ originalRelativeTwoOpenGlued p hp := by
  let d : (properSpanOpenCover p).RelativeGluingData := originalRelativeTwoOpenRelativeData p hp
  exact colimit.ι d.functor WalkingSpan.left

abbrev originalRelativeTwoOpenRight (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    (originalProjectiveComplement p).toScheme ⟶ originalRelativeTwoOpenGlued p hp := by
  let d : (properSpanOpenCover p).RelativeGluingData := originalRelativeTwoOpenRelativeData p hp
  exact colimit.ι d.functor WalkingSpan.right

abbrev originalRelativeTwoOpenOverlap (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    (sourceOverlap p).toScheme ⟶ originalRelativeTwoOpenGlued p hp := by
  let d : (properSpanOpenCover p).RelativeGluingData := originalRelativeTwoOpenRelativeData p hp
  exact colimit.ι d.functor WalkingSpan.zero

theorem originalRelativeTwoOpen_left_cartesian (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    IsPullback (projection p) (originalRelativeTwoOpenLeft p hp)
      (properBaseLeft k) (originalRelativeTwoOpenProjection p hp) := by
  let d : (properSpanOpenCover p).RelativeGluingData := originalRelativeTwoOpenRelativeData p hp
  change IsPullback (d.natTrans.app WalkingSpan.left) (colimit.ι d.functor WalkingSpan.left)
    ((properSpanOpenCover p).f WalkingSpan.left) d.toBase
  exact d.isPullback_natTrans_ι_toBase WalkingSpan.left

theorem originalRelativeTwoOpen_right_cartesian (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    IsPullback (𝟙 (originalProjectiveComplement p).toScheme) (originalRelativeTwoOpenRight p hp)
      (properBaseRight p) (originalRelativeTwoOpenProjection p hp) := by
  let d : (properSpanOpenCover p).RelativeGluingData := originalRelativeTwoOpenRelativeData p hp
  change IsPullback (d.natTrans.app WalkingSpan.right) (colimit.ι d.functor WalkingSpan.right)
    ((properSpanOpenCover p).f WalkingSpan.right) d.toBase
  exact d.isPullback_natTrans_ι_toBase WalkingSpan.right

theorem originalRelativeTwoOpen_overlap_cartesian (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    IsPullback (overlapProjection p) (originalRelativeTwoOpenOverlap p hp)
      (baseOverlapLeft p ≫ properBaseLeft k) (originalRelativeTwoOpenProjection p hp) := by
  let d : (properSpanOpenCover p).RelativeGluingData := originalRelativeTwoOpenRelativeData p hp
  change IsPullback (d.natTrans.app WalkingSpan.zero) (colimit.ι d.functor WalkingSpan.zero)
    ((properSpanOpenCover p).f WalkingSpan.zero) d.toBase
  exact d.isPullback_natTrans_ι_toBase WalkingSpan.zero

/-- The two actual overlap morphisms agree in the glued scheme itself,
not merely after their projection to the plane. -/
theorem originalRelativeTwoOpen_overlap_legs_in_glued (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    (sourceOverlapLeft p ≫ originalRelativeTwoOpenLeft p hp = originalRelativeTwoOpenOverlap p hp) ∧
    (sourceOverlapRight p ≫ originalRelativeTwoOpenRight p hp = originalRelativeTwoOpenOverlap p hp) := by
  let d : (properSpanOpenCover p).RelativeGluingData := originalRelativeTwoOpenRelativeData p hp
  constructor
  · change d.functor.map WalkingSpan.Hom.fst ≫ colimit.ι d.functor WalkingSpan.left =
      colimit.ι d.functor WalkingSpan.zero
    exact colimit.w d.functor WalkingSpan.Hom.fst
  · change d.functor.map WalkingSpan.Hom.snd ≫ colimit.ι d.functor WalkingSpan.right =
      colimit.ι d.functor WalkingSpan.zero
    exact colimit.w d.functor WalkingSpan.Hom.snd


theorem originalRelativeTwoOpen_left_over_plane (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    originalRelativeTwoOpenLeft p hp ≫ originalRelativeTwoOpenProjection p hp =
      projection p ≫ properBaseLeft k :=
  (originalRelativeTwoOpen_left_cartesian p hp).w.symm

theorem originalRelativeTwoOpen_right_over_plane (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    originalRelativeTwoOpenRight p hp ≫ originalRelativeTwoOpenProjection p hp =
      properBaseRight p :=
  (originalRelativeTwoOpen_right_cartesian p hp).w.symm.trans (Category.id_comp _)

end
end EPIPaperI.CriticalProperRelativeGlue
