import EPIPaperISexticOriginalCobleActualEiCanonicalPrescribedTopFromNativeOpen

/-! Full independent original canonical physical top and native
    field residue, arbitrary original x/e and exact prescribed
    chart, all k, no fixed G source proof. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualAffineRefinementCoefficientNaturality EPI.ActualNativeAmbientHomCoefficientOverlap
open EPI.ActualNativeLaurentChartReadback EPI.ActualFieldPointRestrictScalar
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open EPI.ActualOpenModuleFrame EPI.ActualAffineChartGlobalCoordinates
open EPIPaperI.CobleSecondBlowupChart EPIPaperI.CobleWBranchSeries EPIPaperI.CobleWeightedPowerSeriesReadback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev Y₀ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev F₀ := originalCobleDVRFirstGlued K (v K)
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev u := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K)
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B₀ (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev p₀ : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev P₀ (d t : ℕ) := originalCobleWCanonicalActualFramedPolynomialCell K d t p₀
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev hT₁ : (T K).val≤T₁ K :=
  (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K) (Q K).s).ge
private abbrev fE (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev C (i : Fin 10) (d t : ℕ) (b : Bool) :=
  originalCobleActualEulerPrescribedContactRefinement K d t (P₀ K d t) b i
private abbrev idx (b : Bool) (i : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
private abbrev a (b : Bool) (i : Fin 10) := originalCobleEulerAllBranchParameter K (idx b i)
private abbrev pt (b : Bool) (i : Fin 10) := originalCobleGammaAOrderedContactToExceptional K (idx b i)
private abbrev Hb (b : Bool) (i : Fin 10) := paramPolynomial (RingHom.id K) (a K b i) (formA K)
private abbrev ell (d : ℕ) := originalCobleActualPlaneCutXzeroScalar K d

/- The exact original independent statement, without the massive theorem application. Every original binder and actual field expression is retained. -/
set_option linter.unusedVariables false in
def stage16CheckedOriginalCanonicalPrescribedTopFromNativeOpen
    (i : Fin 10) (d t : ℕ) (b : Bool)
    (x : F₀ K) (hx : x∈(U K).val) (hu : IsRegular (u K))
    (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K=originalCobleGammaConormalAChart K)
    (r : C K i d t b)
    (ha : r.r.sourceFrame=nativeDirectSubopenFrame (r.leT.trans (hT₁ K)) (A K t)
      (originalCobleActualSecondRawPhysicalSourceFrame K (A₀ K) hu (Q K).s t))
    (hb : r.r.targetFrame=nativeDirectSubopenFrame (r.leT.trans (hT₁ K)) (B₀ K d)
      (originalCobleActualSecondGammaAFiniteRawTargetFrame K d x hx))
    (hD : branchPointEval K (a K b i) r.data.d≠0)
    (rad slope : (L K r.data.d)ˣ) (m : A K t ⟶ B₀ K d)
    (c : ℕ→Γ(Y₀ K,r.r.chart.A.val))
    (hc : originalCobleActualEiWeightedLocalCoefficient K (v K) i d (d/6) t m r.r -
      homogeneousWeightLift r.r.chart.radius r.r.chart.oldEquation t c ∈
        weightIdeal r.r.chart.radius r.r.chart.oldEquation (t+1))
    (hr : originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.radius =
      algebraMap (H K) (L K r.data.d) (Y K-Polynomial.C (Polynomial.C (a K b i)))*↑rad)
    (hw : originalCobleActualEiCommonWChartRingMap K r.data.d r.r.chart.A.val r.data.f r.r.chart.oldEquation =
      algebraMap (H K) (L K r.data.d) (Z K-(Y K)^2)*↑slope)
    (hRad : branchLocalPointEval K (a K b i) r.data.d hD ↑rad =
      (originalCobleEulerAllBranchPolynomial K).derivative.eval (a K b i))
    (hSlope : branchLocalPointEval K (a K b i) r.data.d hD ↑slope=1) : Prop :=
    let R := r.r.chart.A.val
    let V := fE K i ⁻¹ᵁ R
    let F := originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t) ((AW K).map m)
    ∃ hV : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ V,
      ∀ k : Fin (t/2+1),
        (PowerSeries.coeff t (branchSeriesMap K (a K b i) F)).coeff k.val =
        (ell K d*(Hb K b i)^d)*
        actualFieldPointOpenCoeff (pt K b i) V hV
          (originalCobleActualEiWeightedResidueRead K (v K) i r.r.chart (c k.val))*
        (originalCobleEulerAllBranchPolynomial K).derivative.eval (a K b i)^(t-2*k.val)

end EPIPaperISexticProj.E0AlgebraicSpecialization
