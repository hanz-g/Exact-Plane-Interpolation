import BiranIIOriginalSecondFormalTotalWeightedHOneFiniteTransfer
import BiranIIOriginalFirstSelectedFormalSignedPlaneHOneFinite

/-! Actual total H¹ over the complete DVR on the same marked, two-stage
formal Rees family. The first signed Fin3 all-mask finite result is used
on the identical l, T, pZ, retained vertical ideal and twisting line;
the second horizontal weighted transfer gives finite H¹ of the literal
original total line. This does not claim all-degree total finiteness. -/
namespace BiranII.OriginalSecondFormalSignedPlaneTotalHOneFinite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstSelectedFormalSignedPlaneHOneFinite BiranII.NativeStandardProjectivePlaneIntegral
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
open BiranII.OriginalSecondFormalTotalWeightedHOneFiniteTransfer

def FormalTotalHOneFinite (L : Type u) [CommRing L] {F : Scheme.{u}}
    (rF : F ⟶ Spec (CommRingCat.of L)) (M : F.Modules) : Prop :=
  let _ : F.Over (Spec (CommRingCat.of L)) := ⟨rF⟩
  Module.Finite L (Cohomology M 1)

theorem actual_original_second_formal_signed_plane_total_HOne_finite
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
    (d : ℤ)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := (signedPlaneCoeff k)) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
        Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEt : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))) :
    let D₀ : (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)).Modules := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 3) k) d
    let _S : Scheme.{u} := physicalSecondReesBase R
    let Zb := originalFirstGluedRees (π := (signedPlaneCoeff k)) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    let proj₁ : Zb ⟶ pullback (signedPlaneCoeff k) (originalParameterProjection k) := originalFirstGluedToProduct (π := (signedPlaneCoeff k)) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    let Pu := originalGluedFirstToParameter (π := (signedPlaneCoeff k)) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    let oldMark (i : ι) := BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := (signedPlaneCoeff k)) (p := p) (hbase := hbase) i
    let _X₀ := pullback Pu ((originalGluedCommonParameter (k := k) t))
    let pX := pullback.snd Pu ((originalGluedCommonParameter (k := k) t))
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := l
    let T := pullback pE g
    let f := pullback.fst pE g
    let J : X'.IdealSheafData := originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := (signedPlaneCoeff k))
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E
    ∀ V : (Σ i, Marks i) → X'.affineOpens,
      let U : (Σ i, Marks i) → X'.Opens := fun a => (V a).val
      let W : X'.Opens := originalSecondRelativeOffOpen
        (π := (signedPlaneCoeff k)) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E
      let D : ReesChartData U W := originalSecondRelativePhysicalReesChartData
        (π := (signedPlaneCoeff k)) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := originalFirstPhysicalSigmaOpenMark (π := (signedPlaneCoeff k)) (A := A) (v := v)
        (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M E
      ∀ (hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
        (hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
      let G : GluedSecondRees D := originalSecondRelativeReesBlowup
        (π := (signedPlaneCoeff k)) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let axis (a : Σ i, Marks i) (u : Fin 2) : Γ(E.toScheme,⊤) :=
        (originalPrincipalRatioCoeff E).hom (algebraMap k R (dir a u))
      ∀ (_graphs : ∀ a, ∃ φ : MvPolynomial (Fin 2) Γ(E.toScheme,⊤) →+* Γ(X',(V a).val),
          J.ideal (V a) = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧ φ.Etale),
        let _F := pullback G.toFirst f
        let pF := pullback.snd G.toFirst f
        let j := pullback.fst G.toFirst f
        let K₀ : X'.IdealSheafData := ∏ a ∈ s, ((qE a).ker) ^ weight a
        let _K := K₀.comap f
        let JH : G.obj.IdealSheafData := ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
        let JV : (Zb).IdealSheafData := ∏ i ∈ sV, (((oldMark i).ker).comap proj₁) ^ nV i
        let cX : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu ((originalGluedCommonParameter (k := k) t))
        let pZ : T ⟶ Zb := (f ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu ((originalGluedCommonParameter (k := k) t))
        let qV : G.obj ⟶ Zb := G.toFirst ≫ cX
        let _toY : T ⟶ (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)) := pZ ≫ (proj₁ ≫ pullback.fst (signedPlaneCoeff k) (originalParameterProjection k))
        let fY : G.obj ⟶ (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)) := qV ≫ (proj₁ ≫ pullback.fst (signedPlaneCoeff k) (originalParameterProjection k))
        let Ltrue := siteTensor ((Scheme.Modules.pullback fY).obj D₀) (siteTensor JH.sheaf ((Scheme.Modules.pullback qV).obj JV.sheaf))
        FormalTotalHOneFinite (PowerSeries k) (pF ≫ pullback.snd pE g)
          ((Scheme.Modules.pullback j).obj Ltrue) := by
  classical
  intro D₀ S Zb proj₁ Pu oldMark X₀ pX X' pE g T f J V U W D qE hOwn hOther G axis hGraphs F pF j K₀ K JH JV cX pZ qV toY fY Ltrue
  let _ : IsIntegral (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)) :=
    actual_native_coordinate_projective_space_integral (k := k) (0 : Fin 3)
  let _ : IsProper (signedPlaneCoeff k) := original_projective_plane_to_coefficient_isProper k
  have hCov : (⨆ i : Fin 3, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin 3) k) MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  have hD₀ : HasNativeCofinalFrames D₀ :=
    proj_hasNativeCofinalFrames (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)
      (fun i => MvPolynomial.X_mem_homogeneousSubmodule i) hCov d
  let rT : T ⟶ Spec (CommRingCat.of (PowerSeries k)) := pullback.snd pE g
  let Dfirst : T.Modules := (Scheme.Modules.pullback toY).obj D₀
  let Q : T.Modules := siteTensor Dfirst ((Scheme.Modules.pullback pZ).obj JV.sheaf)
  have hFirst : FormalSignedFirstHOneData k rT Dfirst Q :=
    actual_original_first_selected_formal_signed_plane_HOne_finite
      k p hbase A v hv I hI avoid owns t E l hl sV nV d coord hKer hEt
  have hTransfer : FormalTotalWeightedHOneFiniteTransfer (PowerSeries k)
      (pF ≫ rT) rT ((Scheme.Modules.pullback j).obj Ltrue) Q :=
    actual_original_second_formal_total_weighted_HOne_finite_of_retained_vertical_finite
      (π := (signedPlaneCoeff k)) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E l hl s weight sV nV dir D₀ hD₀ V hOwn hOther hGraphs
  exact hTransfer hFirst.2.2

end
end BiranII.OriginalSecondFormalSignedPlaneTotalHOneFinite
