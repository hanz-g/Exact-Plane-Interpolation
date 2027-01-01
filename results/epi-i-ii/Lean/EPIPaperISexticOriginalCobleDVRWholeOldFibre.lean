import EPIPaperISexticOriginalCobleDVROldFibreCharts
import EPIPaperIOriginalX0MarkedPointNativeReadback

/-! The whole original old marked blowup is the actual closed coefficient
fibre of the first relative Coble scheme. The local coefficient squares
are pasted on the same two real open charts. This is only the first blowup. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane parameterization)
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenBase TwoOpenRees TwoOpenRelativeGlue
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "a₀" => originalCobleOldRosterA K
local notation "b₀" => originalCobleOldRosterB K
local notation "J₀" => originalCobleOldCenterIdeal K
local notation "V₀" => centerComplement J₀
local notation "V" => originalCobleDVROffCenter K v
local notation "G₀" => EPIPaperI.ActualPlaneChartZero.grade K
local notation "G" => originalCobleDVRPlaneGrading K
local notation "Dvr" => PowerSeries K
local notation "ρ" => Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K)))
local notation "c₀" => Proj.toSpecCoeff (R := K) G₀
local notation "c" => Proj.toSpecCoeff (R := Dvr) G

abbrev originalCobleDVROldCoefficientProjection : OriginalCobleGluedOldArm K ⟶ Spec (CommRingCat.of K) :=
  originalCobleGluedOldProjection K ≫ c₀
abbrev originalCobleDVRFirstCoefficientProjection :
    originalCobleDVRFirstGlued K v ⟶ Spec (CommRingCat.of Dvr) :=
  originalCobleDVRFirstProjection K v ≫ c

private theorem old_left_coefficient_read :
    originalCobleOldLeftEmbedding K ≫ originalCobleDVROldCoefficientProjection K =
      actualX₀Projection a₀ b₀ ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* Poly₂ K)) := by
  let j := originalCobleOldLeftEmbedding K
  let p := originalCobleGluedOldProjection K
  let q := actualX₀Projection a₀ b₀
  have h : j ≫ p = q ≫ parameterization K :=
    (originalTwoOpen_left_cartesian a₀ b₀ J₀ rfl).w.symm
  have hφ : parameterization K ≫ c₀ =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* Poly₂ K)) :=
    EPIPaperI.OriginalX0MarkedPointNativeReadback.originalParameterization_overCoefficients
  change j ≫ (p ≫ c₀) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ c₀) h).trans
      ((Category.assoc _ _ _).trans (congrArg (fun t => q ≫ t) hφ)))

private theorem new_left_coefficient_read :
    originalCobleDVRFirstLeft K v ≫ originalCobleDVRFirstCoefficientProjection K v =
      originalCobleDVRLeftProjection K v ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : Dvr →+* Plane K)) := by
  let j := originalCobleDVRFirstLeft K v
  let p := originalCobleDVRFirstProjection K v
  let q := originalCobleDVRLeftProjection K v
  have h : j ≫ p = q ≫ originalCobleDVRPlaneParameterization K :=
    (originalCobleDVRFirstLeft_cartesian K v).w.symm
  change j ≫ (p ≫ c) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ c) h).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun t => q ≫ t) (originalCobleDVRPlaneParameterization_over_base K))))

private theorem old_right_coefficient_read :
    originalCobleDVROldRightInclusion K ≫ originalCobleDVROldCoefficientProjection K =
      Scheme.Opens.ι (X := originalPlane K) V₀ ≫ c₀ := by
  let j := originalCobleDVROldRightInclusion K
  let p := originalCobleGluedOldProjection K
  let i := Scheme.Opens.ι (X := originalPlane K) V₀
  have h : j ≫ p = i :=
    (originalTwoOpen_right_cartesian a₀ b₀ J₀ rfl).w.symm.trans (Category.id_comp i)
  change j ≫ (p ≫ c₀) = _
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ c₀) h)

private theorem new_right_coefficient_read :
    originalCobleDVRFirstRight K v ≫ originalCobleDVRFirstCoefficientProjection K v =
      Scheme.Opens.ι (X := originalCobleDVRPlane K) V ≫ c := by
  let j := originalCobleDVRFirstRight K v
  let p := originalCobleDVRFirstProjection K v
  let i := Scheme.Opens.ι (X := originalCobleDVRPlane K) V
  have h : j ≫ p = i :=
    (originalCobleDVRFirstRight_cartesian K v).w.symm.trans (Category.id_comp i)
  change j ≫ (p ≫ c) = _
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ c) h)

private theorem coefficientRestriction_of_actual_chart
    {Y₀ Y X₀ X T₀ T : Scheme.{u}} {g : Y₀ ⟶ Y} {j₀ : Y₀ ⟶ X₀} {j : Y ⟶ X}
    {f : X₀ ⟶ X} {p₀ : X₀ ⟶ T₀} {p : X ⟶ T} {r : T₀ ⟶ T}
    (hChart : IsPullback g j₀ j f) (hCoeff : IsPullback g (j₀ ≫ p₀) (j ≫ p) r) :
    IsPullback (pullback.snd f j) (pullback.fst f j ≫ p₀) (j ≫ p) r := by
  let e : Y₀ ≅ pullback f j := hChart.flip.isoPullback
  have he₁ : e.hom ≫ pullback.snd f j = g := hChart.flip.isoPullback_hom_snd
  have he₂ : e.hom ≫ pullback.fst f j = j₀ := hChart.flip.isoPullback_hom_fst
  refine hCoeff.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id g).trans he₁.symm
  · rw [Iso.refl_hom, Category.comp_id, ← Category.assoc, he₂]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

theorem originalCobleDVRFirst_closed_fibre :
    IsPullback (originalCobleDVROldToFirst K v) (originalCobleDVROldCoefficientProjection K)
      (originalCobleDVRFirstCoefficientProjection K v) ρ := by
  let f := originalCobleDVROldToFirst K v
  let p₀ := originalCobleDVROldCoefficientProjection K
  let p := originalCobleDVRFirstCoefficientProjection K v
  let C := originalCobleDVRFirstTwoArmCover K v
  change IsPullback f p₀ p ρ
  refine Scheme.isPullback_of_openCover f p₀ p ρ C ?_
  intro i
  change Bool at i
  cases i
  · change IsPullback (pullback.snd f (originalCobleDVRFirstLeft K v))
      (pullback.fst f (originalCobleDVRFirstLeft K v) ≫ p₀)
      (originalCobleDVRFirstLeft K v ≫ p) ρ
    apply coefficientRestriction_of_actual_chart (originalCobleDVROldToFirst_left_chart K v)
    change IsPullback (originalCobleDVRMarkedProjCut K v)
      (originalCobleOldLeftEmbedding K ≫ originalCobleDVROldCoefficientProjection K)
      (originalCobleDVRFirstLeft K v ≫ originalCobleDVRFirstCoefficientProjection K v) ρ
    rw [old_left_coefficient_read K, new_left_coefficient_read K v]
    exact originalCobleDVRMarkedProjCut_coeff_fibre K v
  · change IsPullback (pullback.snd f (originalCobleDVRFirstRight K v))
      (pullback.fst f (originalCobleDVRFirstRight K v) ≫ p₀)
      (originalCobleDVRFirstRight K v ≫ p) ρ
    apply coefficientRestriction_of_actual_chart (originalCobleDVROldToFirst_right_chart K v)
    change IsPullback (originalCobleDVRRightArmCut K v)
      (originalCobleDVROldRightInclusion K ≫ originalCobleDVROldCoefficientProjection K)
      (originalCobleDVRFirstRight K v ≫ originalCobleDVRFirstCoefficientProjection K v) ρ
    rw [old_right_coefficient_read K, new_right_coefficient_read K v]
    exact originalCobleDVRRightArmCut_coeff_fibre K v

end EPIPaperISexticProj.E0AlgebraicSpecialization
