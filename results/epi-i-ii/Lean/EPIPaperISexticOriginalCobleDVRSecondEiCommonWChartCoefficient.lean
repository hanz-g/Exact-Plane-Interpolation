import EPIPaperISexticOriginalCobleDVRSecondGlobalWPolynomialReadback
import EPIActualNativeCommonArrowHomCoefficient
import EPIActualNativeAmbientHomCoefficientOverlap
import EPIPaperISexticOriginalCobleDVRSecondEiWeightedFramedCover
import EPIPaperICobleWBranchSeries

/-! The actual total extending coefficient on an affine chart along
E_i and the actual W polynomial coefficient agree up to one unit
on a literal common refinement. Both retain their specific framed
native section and actual composite arrows to the same total family. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open EPI.ActualNativeGlobalFramePullbackCoefficient EPI.ActualNativeAmbientHomCoefficientOverlap
open EPI.ActualAffineChartGlobalCoordinates
open EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev C (i : Fin 10) (d t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d (d/6) t
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev H := WChartRing K
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev wProj := w K v ≫ c K v
private abbrev L (D : H K) := Localization.Away D

def originalCobleWPolynomialCommonRefinementArrow (D : H K)
    {X : Scheme.{u}} (e : X ≅ Spec (CommRingCat.of (H K))) :
    Spec (CommRingCat.of (L K D)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap (H K) (L K D))) ≫ e.inv

def originalCobleActualEiCommonWChartRingMap (D : H K)
    {X : Scheme.{u}} (U : X.Opens)
    (g : Spec (CommRingCat.of (L K D)) ⟶ U.toScheme) :
    Γ(X,U) →+* L K D :=
  ((Scheme.ΓSpecIso (CommRingCat.of (L K D))).hom.hom.comp g.appTop.hom).comp U.topIso.inv.hom

theorem original_coble_actual_Ei_and_W_chart_coefficients_same_common_refinement
    (i : Fin 10) (d t : ℕ) (r : C K v i d t) (P₀ : P K v d t)
    (D : H K) (g₀ : Spec (CommRingCat.of (L K D)) ⟶ r.chart.A.val.toScheme)
    (h : g₀ ≫ r.chart.A.val.ι =
      originalCobleWPolynomialCommonRefinementArrow K D P₀.affine ≫ (P₀.U.ι ≫ wProj K v)) :
    ∃ u : (L K D)ˣ, ∀ m : A K v t ⟶ B K v d,
      originalCobleActualEiCommonWChartRingMap K D r.chart.A.val g₀
        (ambientNativeHomFrameCoefficient m r.chart.A.val r.sourceFrame r.targetFrame) =
      (↑u : L K D) * algebraMap (H K) (L K D)
        (originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m)) := by
  let U₀ := r.chart.A.val
  let U₁ := P₀.U
  let f₀ := U₀.ι
  let f₁ := U₁.ι ≫ wProj K v
  let g₁ := originalCobleWPolynomialCommonRefinementArrow K D P₀.affine
  let R₀ := restrictFunctor f₀
  let R₁ := AW K v ⋙ restrictFunctor U₁.ι
  let e₀ := restrictFunctorIsoPullback f₀
  let e₁ : R₁ ≅ pullback f₁ :=
    Functor.isoWhiskerLeft (AW K v) (restrictFunctorIsoPullback U₁.ι) ≪≫
      Functor.isoWhiskerRight (pullbackComp (w K v) (c K v)) (pullback U₁.ι) ≪≫
        pullbackComp U₁.ι (wProj K v)
  let a₀ := r.sourceFrame ≪≫ e₀.app (A K v t)
  let b₀ := r.targetFrame ≪≫ e₀.app (B K v d)
  let a₁ := P₀.sourceFrame ≪≫ e₁.app (A K v t)
  let b₁ := P₀.targetFrame ≪≫ e₁.app (B K v d)
  obtain ⟨u,hu⟩ := actual_native_Hom_coefficients_on_same_common_arrow_unit_ratio
    f₀ f₁ g₀ g₁ h a₀ b₀ a₁ b₁
  let e := Scheme.ΓSpecIso (CommRingCat.of (L K D))
  refine ⟨Units.map e.hom.hom.toMonoidHom u,fun m => ?_⟩
  let r₀ := ambientNativeHomFrameCoefficient m U₀ r.sourceFrame r.targetFrame
  let r₁ := trueNativeGlobalFrameCoefficient (R₁.map m) P₀.sourceFrame P₀.targetFrame
  have h₀ : trueNativeGlobalFrameCoefficient ((pullback f₀).map m) a₀ b₀ =
      U₀.topIso.inv r₀ := by
    have hE := actual_native_global_frame_coefficient_transport_naturalIso e₀ m r.sourceFrame r.targetFrame
    exact hE.trans (U₀.topIso.hom_inv_id_apply _).symm
  have h₁ : trueNativeGlobalFrameCoefficient ((pullback f₁).map m) a₁ b₁ = r₁ :=
    actual_native_global_frame_coefficient_transport_naturalIso e₁ m P₀.sourceFrame P₀.targetFrame
  have hPoly : originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m) =
      affineChartGlobalCoordinates P₀.affine r₁ :=
    originalCobleActualWPolynomialReadback_apply K v d t P₀ ((AW K v).map m)
  have hRead : e.hom (g₁.appTop r₁) =
      algebraMap (H K) (L K D) (affineChartGlobalCoordinates P₀.affine r₁) := by
    let a := CommRingCat.ofHom (algebraMap (H K) (L K D))
    have hNat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality a) (P₀.affine.inv.appTop r₁)
    have hComp := ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop (Spec.map a) P₀.affine.inv) r₁
    change e.hom (g₁.appTop r₁) = _
    exact (congrArg e.hom hComp).trans hNat
  have hM := hu m
  rw [h₀,h₁] at hM
  change e.hom (g₀.appTop (U₀.topIso.inv r₀)) =
    (↑(Units.map e.hom.hom.toMonoidHom u) : L K D) * algebraMap (H K) (L K D)
      (originalCobleActualWPolynomialReadback K v d t P₀ ((AW K v).map m))
  exact (congrArg e.hom hM).trans
    ((map_mul e.hom.hom _ _).trans (congrArg ((e.hom (↑u : Γ(Spec (CommRingCat.of (L K D)),⊤))) * ·)
      (hRead.trans (congrArg (algebraMap (H K) (L K D)) hPoly.symm))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
