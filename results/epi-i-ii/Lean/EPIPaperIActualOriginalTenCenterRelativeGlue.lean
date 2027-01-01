import EPIPaperIActualOriginalTenCenterRelativeCover
import EPIPaperIActualOriginalTenCenterTwoOpenRees

/-! Actual relative gluing of the verified finite-center Rees arm and the
center-complement identity on the original projective plane. This file only
asserts gluing and chart pullbacks, not a blowup universal property. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenBase TwoOpenRees TwoOpenRelativeCover

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev actualSourceSpan (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData) :
    WalkingSpan ⥤ Scheme.{u} :=
  span (sourceOverlapLeft a b I) (sourceOverlapRight a b I)

private def actualSourceNat (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData) :
    actualSourceSpan a b I ⟶ originalBaseSpan I :=
  spanHomMk (overlapProjection a b I) (actualX₀Projection a b)
    (𝟙 (Scheme.Opens.toScheme (X := originalPlane K) (centerComplement I))) (sourceOverlapLeft_isPullback a b I).w.symm
    (by exact Category.comp_id (sourceOverlapRight a b I))

private theorem actualSourceNat_equifibered (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    (actualSourceNat a b I).Equifibered := by
  intro i j t
  change WalkingSpan.Hom i j at t
  cases t with
  | id i =>
    let F := actualSourceSpan a b I
    let G := originalBaseSpan I
    let q : F.obj i ⟶ G.obj i := (actualSourceNat a b I).app i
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
    · exact (sourceOverlapLeft_isPullback a b I).flip
    · exact (sourceOverlapRight_isPullback a b I hI).flip

/-- The actual relative gluing datum, with no user-supplied Cartier/π square. -/
def originalTwoOpenRelativeData (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    (originalSpanOpenCover a b I hI).RelativeGluingData where
  functor := actualSourceSpan a b I
  natTrans := by
    change actualSourceSpan a b I ⟶ originalBaseSpan I
    exact actualSourceNat a b I
  equifibered := by
    change (actualSourceNat a b I).Equifibered
    exact actualSourceNat_equifibered a b I hI

abbrev originalTwoOpenGlued (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :=
  (originalTwoOpenRelativeData a b I hI).glued

abbrev originalTwoOpenProjection (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    originalTwoOpenGlued a b I hI ⟶ originalPlane K :=
  (originalTwoOpenRelativeData a b I hI).toBase

abbrev originalTwoOpenLeft (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    actualX₀Rees a b ⟶ originalTwoOpenGlued a b I hI := by
  let d : (originalSpanOpenCover a b I hI).RelativeGluingData := originalTwoOpenRelativeData a b I hI
  exact colimit.ι d.functor WalkingSpan.left

abbrev originalTwoOpenRight (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    (Scheme.Opens.toScheme (X := originalPlane K) (centerComplement I)) ⟶ originalTwoOpenGlued a b I hI := by
  let d : (originalSpanOpenCover a b I hI).RelativeGluingData := originalTwoOpenRelativeData a b I hI
  exact colimit.ι d.functor WalkingSpan.right

abbrev originalTwoOpenOverlap (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    (sourceOverlap a b I).toScheme ⟶ originalTwoOpenGlued a b I hI := by
  let d : (originalSpanOpenCover a b I hI).RelativeGluingData := originalTwoOpenRelativeData a b I hI
  exact colimit.ι d.functor WalkingSpan.zero

theorem originalTwoOpen_left_cartesian (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    IsPullback (actualX₀Projection a b) (originalTwoOpenLeft a b I hI)
      (parameterization K) (originalTwoOpenProjection a b I hI) := by
  let d : (originalSpanOpenCover a b I hI).RelativeGluingData := originalTwoOpenRelativeData a b I hI
  change IsPullback (d.natTrans.app WalkingSpan.left) (colimit.ι d.functor WalkingSpan.left)
    ((originalSpanOpenCover a b I hI).f WalkingSpan.left) d.toBase
  exact d.isPullback_natTrans_ι_toBase WalkingSpan.left

theorem originalTwoOpen_right_cartesian (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    IsPullback (𝟙 (Scheme.Opens.toScheme (X := originalPlane K) (centerComplement I))) (originalTwoOpenRight a b I hI)
      (Scheme.Opens.ι (X := originalPlane K) (centerComplement I)) (originalTwoOpenProjection a b I hI) := by
  let d : (originalSpanOpenCover a b I hI).RelativeGluingData := originalTwoOpenRelativeData a b I hI
  change IsPullback (d.natTrans.app WalkingSpan.right) (colimit.ι d.functor WalkingSpan.right)
    ((originalSpanOpenCover a b I hI).f WalkingSpan.right) d.toBase
  exact d.isPullback_natTrans_ι_toBase WalkingSpan.right

theorem originalTwoOpen_overlap_cartesian (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    IsPullback (overlapProjection a b I) (originalTwoOpenOverlap a b I hI)
      (baseOverlapLeft I ≫ parameterization K) (originalTwoOpenProjection a b I hI) := by
  let d : (originalSpanOpenCover a b I hI).RelativeGluingData := originalTwoOpenRelativeData a b I hI
  change IsPullback (d.natTrans.app WalkingSpan.zero) (colimit.ι d.functor WalkingSpan.zero)
    ((originalSpanOpenCover a b I hI).f WalkingSpan.zero) d.toBase
  exact d.isPullback_natTrans_ι_toBase WalkingSpan.zero

/-- The two actual overlap morphisms agree in the glued scheme itself,
not merely after their projection to the plane. -/
theorem originalTwoOpen_overlap_legs_in_glued (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    (sourceOverlapLeft a b I ≫ originalTwoOpenLeft a b I hI = originalTwoOpenOverlap a b I hI) ∧
    (sourceOverlapRight a b I ≫ originalTwoOpenRight a b I hI = originalTwoOpenOverlap a b I hI) := by
  let d : (originalSpanOpenCover a b I hI).RelativeGluingData := originalTwoOpenRelativeData a b I hI
  constructor
  · change d.functor.map WalkingSpan.Hom.fst ≫ colimit.ι d.functor WalkingSpan.left =
      colimit.ι d.functor WalkingSpan.zero
    exact colimit.w d.functor WalkingSpan.Hom.fst
  · change d.functor.map WalkingSpan.Hom.snd ≫ colimit.ι d.functor WalkingSpan.right =
      colimit.ι d.functor WalkingSpan.zero
    exact colimit.w d.functor WalkingSpan.Hom.snd

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue
