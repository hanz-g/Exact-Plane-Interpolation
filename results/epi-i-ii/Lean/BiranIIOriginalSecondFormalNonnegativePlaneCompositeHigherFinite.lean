import BiranIIOriginalSecondFormalCompositeHigherBaseChange
import BiranIIOriginalSecondFormalTotalHigherRetainedVerticalComparison
import BiranIIOriginalFirstSelectedFormalSignedPlaneHigherZero
import BiranIINativeFormalNestedCompositeCohomology

/-! For nonnegative plane degree, remove the horizontal weighted ideal in degrees ≥ 2 and apply higher vanishing to the retained vertical line. The Cartesian comparison identifies the nested line with the composite family for the same l. -/
namespace BiranII.OriginalSecondFormalNonnegativePlaneCompositeHigherFinite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstSelectedFormalSignedPlaneHigherZero BiranII.NativeStandardProjectivePlaneIntegral
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w


attribute [local instance] MvPolynomial.gradedAlgebra
universe w'
private abbrev signedPlaneCoeff (K : Type u) [Field K] :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 3) K) ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecCoeff (R := K) (MvPolynomial.homogeneousSubmodule (Fin 3) K)
private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

open BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit
open BiranII.OriginalFirstPhysicalSecondAffineRees
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra
open BiranII.OriginalSecondOwnAffineReesOffCenterIso BiranII.OpenChartOffSupportSeam
open BiranII.OriginalSecondOwnAffineOffCenterCartesian
open BiranII.OriginalSecondRelativeGlueBase
open BiranII.SecondRelativeReesFixedDiagram
open BiranII.OriginalSecondRelativeReesPhysicalCharts
open BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalSecondRelativeReesMarkedChartSpec
open BiranII.OriginalSelectedFormalBranchFlat
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open BiranII.OriginalSecondBaseWeightedMarkedIdeal BiranII.WeightedHorizontalComplement
open BiranII.NativeFlatPulledWeightedDirectImage BiranII.NativeIdealDirectImage
open BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstSelectedFormalGenericIso BiranII.OriginalFirstSelectedFormalGenericFibre
open BiranII.OriginalFormalFractionParameter BiranII.OriginalSecondFormalGenericFibre
open BiranII.OriginalSecondFormalGenericOff BiranII.OriginalFirstGenericVerticalIdealUnit
open BiranII.OriginalSecondGenericWeightedDirectImage BiranII.NativeGenericWeightedLineDropVertical
open BiranII.NativeWeightedLineDirectImage BiranII.NativeFlatPulledReesCharts
open BiranII.OriginalSecondHorizontalRegularAtlas BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPI.ActualSiteTensorSection
open BiranII.NativeFlatPulledWeightedHOneOverRing BiranII.SecondNativeWholeLineCofinalFrames
open BiranII.OriginalFirstSelectedFormalTotalIntegral BiranII.OriginalSecondFormalTotalIntegral
open BiranII.NativeTotalWeightedLineRetainVertical
open BiranII.NativeFlatPulledAffineChart BiranII.NativeFlatPulledGraphOffNonempty
open BiranII.OriginalSecondFormalTotalHigherRetainedVerticalComparison

open BiranII.NativeFormalNestedCompositeCohomology

def FormalCompositeHigherFiniteZeroInputs (k : Type u) [Field k] {X : Scheme.{u}}
    (rA : X ⟶ Spec (CommRingCat.of (PowerSeries k))) (MA : X.Modules) : Prop :=
    let _ : X.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rA⟩
    ∀ degree : ℕ, Module.Finite (PowerSeries k) (Cohomology MA (degree+2)) ∧
      Subsingleton (Cohomology MA (degree+2))

theorem actual_original_second_formal_nonnegative_plane_composite_higher_finite
    {k R : Type u} [Field k] [CommRing R]
    {ι : Type w} [Finite ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k))))
    (hbase : ∀ i, p i ≫ (signedPlaneCoeff k) = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k))) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ (signedPlaneCoeff k) = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (I : (pullback (signedPlaneCoeff k) (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := (signedPlaneCoeff k)) (p := p) (hbase := hbase) i).ker)
    (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    [Algebra k R] {Marks : ι → Type w'}
    [Finite (Σ i, Marks i)]
    (hProper : IsProper (originalGluedFirstToParameter (π := (signedPlaneCoeff k)) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)))
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → (OriginalFirstPhysicalRosterEntry (π := (signedPlaneCoeff k)) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns) i t r))
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ (originalGluedCommonParameter (k := k) t) = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    [Etale (E.ι ≫ (originalGluedCommonParameter (k := k) t))] (hl : (l ≫ E.ι) ≫ (originalGluedCommonParameter (k := k) t) = Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)))
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (sV : Finset ι) (nV : ι → ℕ) (dir : (Σ i, Marks i) → Fin 2 → k)
    (d : ℕ)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := (signedPlaneCoeff k)) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
        Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEt : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))) :
    let D₀ : (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)).Modules := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 3) k) (d : ℤ)
    BiranII.OriginalSecondFormalCompositeHigherBaseChange.OnComposite (signedPlaneCoeff k) p hbase A v hv I hI avoid owns
      t r M h0 E l s weight sV nV dir D₀ (fun rA MA =>
        FormalCompositeHigherFiniteZeroInputs k rA MA) := by
  classical
  unfold BiranII.OriginalSecondFormalCompositeHigherBaseChange.OnComposite
  intro D₀ S X₀ pX X' pE g T f J V U W D qE hOwn hOther G axis hGraphs F pF j K₀ K JH JV cX pZ qV toY fY Ltrue pG Xtotal jA rA MA
  let _ : IsIntegral (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)) :=
    actual_native_coordinate_projective_space_integral (k := k) (0 : Fin 3)
  let _ : IsProper (signedPlaneCoeff k) := original_projective_plane_to_coefficient_isProper k
  have hD₀ : HasNativeCofinalFrames D₀ :=
    BiranII.NativeFormalPlaneSignedHigherZero.signedPlaneFrames k (d : ℤ)
  let _ : Xtotal.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rA⟩
  intro degree
  obtain ⟨e⟩ := (BiranII.OriginalSecondFormalCompositeHigherBaseChange.actual_original_second_formal_composite_higher_base_change
      (π := signedPlaneCoeff k) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
      hProper t r M h0 E l hl s weight sV nV dir D₀ hD₀ coord hKer hEt V hOwn hOther hGraphs degree).1
  have hd : (-2 : ℤ) ≤ (d : ℤ) := le_trans (by decide : (-2 : ℤ) ≤ 0) (Int.natCast_nonneg d)
  have hA : Subsingleton (Cohomology MA (degree+2)) :=
    e.toEquiv.subsingleton_congr.mpr
      (BiranII.NativeFormalPlaneSignedHigherZero.actual_native_formal_plane_signed_higher_zero k d hd degree)
  exact ⟨Module.Finite.of_surjective (0 : PowerSeries k →ₗ[PowerSeries k]
    Cohomology MA (degree+2)) (fun x => ⟨0,hA.elim _ x⟩),hA⟩
end
end BiranII.OriginalSecondFormalNonnegativePlaneCompositeHigherFinite
