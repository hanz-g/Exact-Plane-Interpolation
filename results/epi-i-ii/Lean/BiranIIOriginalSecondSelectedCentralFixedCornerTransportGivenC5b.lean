import BiranIINativeSelectedMarkedDirectionCorner
import BiranIIOriginalSecondSelectedCentralFixedOuterDerivedCorner
import BiranIIOriginalPhysicalSelectedFamilyFromAffineMarks
/-! Actual original §2.1 and degree zero of §3 over the selected field k.
This is the same D₀ / horizontal / vertical tensor L pulled to the exact
selected K→k fiber; no other component of Spec K enters the equalizer. -/
namespace BiranII.OriginalSecondSelectedCentralFixedCornerTransportGivenC5b
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

variable (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))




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
open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks

open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondOwnAffineParameterZeroChart
open BiranII.OriginalSecondOwnAffineReesParameterCutGraded
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open BiranII.SecondReesPhysicalCutCoverCore
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedChart
open BiranII.OriginalSecondRelativeReesPhysicalCutOffChart
open BiranII.OriginalSecondCenterPhysicalParameterZeroCover

open BiranII.OriginalFirstPrebaseStrictSurfaceImage BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalSurfaceAffineLabel
open BiranII.SecondCutSchematicUnionOpenTest BiranII.SecondCutMarkedVerticalIdealZero
open BiranII.OriginalFirstPhysicalFiniteUnionAmbientReadback

local notation "Zb" => (BiranII.OriginalFirstCenterRelativeGlued.originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "za" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu za)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "strictI" => (originalFirstPrebaseStrictSurfaceImageIdeal (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

open BiranII.OriginalSecondPhysicalSchematicCentralUnion BiranII.OriginalSecondPhysicalCentralVerticalDisjoint
open BiranII.NativeFiniteSchematicUnionLineSections BiranII.NativeClosedLineDiagram
open EPI.ActualOpenDualFrame Opposite

open BiranII.OriginalSecondPhysicalSelectedSchematicCentralUnion

open BiranII.OriginalSecondSelectedCentralNativeLineSections
open BiranII.OriginalFirstWeightedVerticalGlobalAtlas BiranII.OriginalSecondHorizontalRegularAtlas
open BiranII.SecondNativeWholeLineCofinalFrames
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport
open scoped BigOperators

local notation "proj₁" => (BiranII.OriginalFirstCenterRelativeGlued.originalFirstGluedToProduct
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondWholeWeightedKCofinal BiranII.OriginalSecondSelectedCentralClosedIdealInputs
open BiranII.SelectedClosedLineEqualizerCore

open BiranII.OriginalSecondSelectedCentralWeightedLineSections
open BiranII.OriginalSecondSelectedCentralVerticalRestriction
open BiranII.OriginalSecondSelectedAttachingPrescribedJetDefect
open BiranII.OriginalSecondSelectedVerticalPrescribedUpperJetSections
open BiranII.NativeCanonicalBetaUpperReadback BiranII.NativeSelectedAttachingDefectComparison
open BiranII.OriginalTauFirstPlaneLabels EPIPaperI.CriticalProjectiveX0WeightFrame
attribute [local instance] MvPolynomial.gradedAlgebra
open BiranII.OriginalSecondSelectedCentralWeightedPrescribedVerticalJets
open BiranII.OriginalSecondPhysicalVerticalComponent
open BiranII.NativeCentralCornerFromSelectedVerticalJets BiranII.NativeCentralMultiSeam BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativePushforwardGlobalSectionsCokernel
open AlgebraicGeometry.Scheme.Modules
/-! Same selected original family and all original labels (including zero old weights): actual
corner inequality over k. Every local Bsel is the actual selected pullback, and bSel,w are the
actual canonical marked plane arrows. Here δ is the ordered jet cokernel. The comparison with
derived H¹ is a separate step. -/
open BiranII.OriginalSecondSelectedVerticalPrescribedGammaJets BiranII.NativeCanonicalGammaJetComparison
open TauCeti.AlgebraicGeometry.Scheme.Modules
/-! Exact derived central-fibre lower corner. Keep the one original selected family, its actual
local Bsel/L and actual old-line restriction map. Convert the ordered jet defect δ to the true
native H¹ of the SAME actual Mlocal over the SAME actual rB; no witness b/w comparison is needed
because the gamma result has neither. -/
open BiranII.OriginalSecondSelectedStrictWeightedLine BiranII.OriginalSecondSelectedFixedMarkedLayerMaps
open BiranII.NativeCentralFixedOuterDerivedCorner BiranII.NativeCentralFixedOuterLayerMap
open BiranII.NativeIsoGroundGlobalSections BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.OriginalFirstPlaneCoordinateWitness BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.NativeTopJetTraceMotion EPI.ActualSiteTensorSection
open BiranII Module LinearMap
open BiranII.OriginalSecondSelectedCentralFixedOuterDerivedCorner
open BiranII.OriginalFirstPhysicalSelectedVerticalCutIso BiranII.OriginalFirstPhysicalVerticalLabel
open BiranII.NativeSelectedMarkedDirectionCorner
set_option linter.unusedVariables false in
theorem actual_original_second_selected_central_fixed_corner_transport_from_c5b
    [Finite (Σ i, Marks i)] [IsSeparated π] [IsIntegral Y] [Fintype ι] [DecidableEq ι] [Infinite k]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hEtBase : Etale (E.ι ≫ mu t))
    (hPoint : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E)
    (hProper : IsProper Pu)
    (hGood : E ≤ originalFirstPhysicalSigmaRosterGoodOpen
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0)
    (coords0 : ∀ i : ι, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer0 : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
        Ideal.span (Set.range fun a : Fin 2 => coords0 i (MvPolynomial.X a)))
    (hEtale0 : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coords0 i)))))
    [DecidableEq (Σ i, Marks i)]
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ)
    (dir : (Σ i, Marks i) → Fin 2 → k)
    (hr : ∀ z : k, r (algebraMap k R z) = z)
    (hAxes : ∀ (a : Σ i, Marks i) (j : Fin 2),
      (M a.1 a.2).graph (Polynomial.C (coords0 a.1 (MvPolynomial.X j))) =
        (M a.1 a.2).graph Polynomial.X * algebraMap k R (dir a j))
    (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (P₀ : ∀ i, Marks i → k × k) (HOld : Finset ι → ℤ) :
    let sV : Finset ι := Finset.univ
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    ∀ V : (Σ i, Marks i) → X'.affineOpens,
      let U : (Σ i, Marks i) → X'.Opens := fun a => (V a).val
      let W : X'.Opens := originalSecondRelativeOffOpen
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E
      let D : ReesChartData U W := originalSecondRelativePhysicalReesChartData
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V

      let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
      ∀ (hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
        (hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
      let G : GluedSecondRees D := originalSecondRelativeReesBlowup
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
      let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
      let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
      let JC : Ideal C := Ideal.span ({uE t} : Set C)
      let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
      let jC : C ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk JC)
      let g : CommRingCat.of k ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
          ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
      let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
      let F : Scheme.{u} := pullback pE sZero
      let fBase : F ⟶ Spec K := pullback.snd pE sZero
      let fCut : F ⟶ X' := pullback.fst pE sZero
      let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let B : (Σ i, Marks i) → CommRingCat.{u} := fun a => Γ(X', U a)
      let cV : ∀ a, C ⟶ B a := fun a => originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E (V a)
      let J2 : ∀ a, Ideal (B a) := fun a => originalFirstPhysicalSecondAffineIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let τV : ∀ a, B a := fun a => (cV a).hom (uE t)
      let c : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Jv (i : ι) : X'.IdealSheafData := (emb i).ker.comap c
      let I₀ : F.IdealSheafData := (strictI).comap (fCut ≫ c)
      let axis (a : Σ i, Marks i) (j : Fin 2) : C := uE (algebraMap k R (dir a j))
      ∀ (_hGraph : ∀ a, ∃ φ : MvPolynomial (Fin 2) C →+* B a,
          J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧
          φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = (cV a).hom ∧ φ.Flat)
        (_hReg : ∀ (a : Σ i, Marks i) (n : ℕ),
        IsLeftRegular (Ideal.Quotient.mk ((J2 a) ^ n) (τV a)))
        (_hCut : ∀ a : Σ i, Marks i,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι),
      let Istrict : L.obj.IdealSheafData := I₀.comap L.toFirstZero
      let Inv (i : ι) : L.obj.IdealSheafData := ((Jv i).comap G.toFirst).comap L.toTotal
      let JV : (Zb).IdealSheafData := ∏ i ∈ sV,
        ((BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
          (π := π) (p := p) (hbase := hbase) i).ker.comap proj₁) ^ nV i
      let JH : G.obj.IdealSheafData := ∏ a ∈ sH, (((qE a).ker).comap G.toFirst) ^ nH a
      let qV : G.obj ⟶ Zb := G.toFirst ≫ c
      let fY : G.obj ⟶ Y := qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
      let Dline : G.obj.Modules := (Scheme.Modules.pullback fY).obj D₀
      let Vline : G.obj.Modules := (Scheme.Modules.pullback qV).obj JV.sheaf
      let Ltrue : G.obj.Modules := TauCeti.SheafOfModules.tensorProduct G.obj.sheaf Dline
        (TauCeti.SheafOfModules.tensorProduct G.obj.sheaf JH.sheaf Vline)
      let N₀ : L.obj.Modules := (Scheme.Modules.pullback L.toTotal).obj Ltrue
      ∀ (α : K ⟶ CommRingCat.of k)
        (_hα : g ≫ α = 𝟙 (CommRingCat.of k))
        (_hResidue : Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r))
        (_hOpen : IsOpenImmersion (Spec.map α)) (_hFlat : Flat (Spec.map α)),
        let fZ := L.toFirstZero ≫ fBase
        let Zk : Scheme.{u} := pullback fZ (Spec.map α)
        let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
        let Isel : Zk.IdealSheafData := Istrict.comap a
        let Jsel (i : ι) : Zk.IdealSheafData := (Inv i).comap a
        let Mcentral : Zk.Modules := (Scheme.Modules.pullback a).obj N₀
        let rZ := pullback.snd fZ (Spec.map α)
        let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
        let _ : Zk.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
        let Ipre := strictI
        let upre := Ipre.subschemeι ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let Mpre : Ipre.subscheme.Modules := siteTensor
          ((Scheme.Modules.pullback upre).obj D₀) ((Scheme.Modules.pullback Ipre.subschemeι).obj JV.sheaf)
        let Ei (i : ι) : Scheme.{u} := pullback uY (p i)
        let Eabs (i : ι) : Ei i ⟶ Zb := emb i
        let ground (i : ι) := pullback.snd uY (p i)
        let Rold (i : ι) := Ipre.comap (Eabs i)
        let baseOld (i : ι) := (Rold i).subschemeι ≫ ground i
        let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
        let PPlane : Scheme.{u} := Proj PP
        let jL : (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k) ⟶ PPlane := projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
        let _ : Ipre.subscheme.Over (Spec (CommRingCat.of k)) := ⟨upre ≫ π⟩
        let _ : ∀ i, Finite (Marks i) := fun i =>
          Finite.of_injective (fun mm => (⟨i,mm⟩ : Σ j, Marks j)) (by
            intro a b h
            exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        let _ : ∀ i, Fintype (Marks i) := fun i => Fintype.ofFinite (Marks i)
        let FOwn (i : ι) : Finset (Marks i) := (Finset.univ : Finset (Marks i)).filter (fun mm : Marks i => (⟨i,mm⟩ : Σ j, Marks j) ∈ sH)
        let coords (i : ι) : Marks i → k × k := fun mm => (dir ⟨i,mm⟩ 0,dir ⟨i,mm⟩ 1)
        let hWeight (i : ι) : Marks i → ℕ := fun mm => nH ⟨i,mm⟩
        ∀ (hFin : Module.Finite k Γ(Mpre,⊤))
          (rOld : ∀ i, (Rold i).subscheme ⟶ Ipre.subscheme)
          (ePold : ∀ i, Ei i ≅ PPlane)
          (eRold : ∀ i, (Rold i).subscheme ≅ (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k))
          (eTraceOld : ∀ i, (Scheme.Modules.pullback (rOld i)).obj Mpre ≅
            (Scheme.Modules.pullback (eRold i).hom).obj (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingTwist k (nV i : ℤ)))
          (hGeomOld : ∀ i,
            IsPullback (Rold i).subschemeι (rOld i) (Eabs i) Ipre.subschemeι ∧
            rOld i ≫ upre = baseOld i ≫ p i ∧
            OriginalFirstPlaneCoordinates
              (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
              (hI := hI) (avoid := avoid) (owns := owns) i (coords0 i) (hKer0 i) (ePold i) ∧
            (ePold i).hom ≫ Proj.toSpecCoeff (R := k) PP = ground i ∧
            IsPullback (Rold i).subschemeι (eRold i).hom (ePold i).hom jL ∧
            (eRold i).hom ≫ BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingGround k = baseOld i)
          (c₀ : ι → ℕ),
        let _ : Module.Finite k Γ(Mpre,⊤) := hFin
        let rFixed (i : ι) : Γ(Mpre,⊤) →ₗ[k] Layer k (nV i) := by
          let _ : (Rold i).subscheme.Over (Spec (CommRingCat.of k)) := ⟨baseOld i⟩
          let _ : (rOld i).IsOver (Spec (CommRingCat.of k)) := ⟨by
            change rOld i ≫ upre ≫ π = baseOld i
            rw [← Category.assoc,(hGeomOld i).2.1,Category.assoc,hbase,Category.comp_id]⟩
          exact nativeFixedOldAttachingLayerMap k (rOld i) Mpre (nV i) (eRold i)
            (hGeomOld i).2.2.2.2.2 (eTraceOld i)
        let Wsel (i : ι) := LinearMap.range (topJetTrace
          (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => coords i a.val) (nV i))
        (∀ i, BiranII.codim (Wsel i) = c₀ i) →
        bestCorner (outerCount rFixed) (fun i => (c₀ i : ℤ)) Finset.univ ∅
          (finrank k (accepted rFixed Wsel Finset.univ) : ℤ) →
        let Vbase (i : ι) : Scheme.{u} := (Jv i).subscheme
        let eV (i : ι) : Vbase i ⟶ X' := (Jv i).subschemeι
        let JG (i : ι) := (Jv i).comap G.toFirst
        let bV (i : ι) : (JG i).subscheme ⟶ Vbase i :=
          ((Jv i).comapIso G.toFirst).hom ≫ pullback.snd G.toFirst (eV i)
        let JcenterSel := originalFirstPhysicalSigmaGoodOpenCenterIdeal
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E
        (outerCount rFixed = HOld) →
        (∀ i, codim (range (selectedMovedTrace FOwn hWeight P₀ nV i)) = c₀ i) →
        (∀ i,
          finrank k (ker (atSites (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => coords i a.val) (nV i))) =
            finrank k (ker (atSites (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => P₀ i a.val) (nV i))) ∧
          finrank k (Targets k (fun a : FOwn i => hWeight i a.val) ⧸
            range (atSites (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => coords i a.val) (nV i+1))) =
            finrank k (Targets k (fun a : FOwn i => hWeight i a.val) ⧸
              range (atSites (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => P₀ i a.val) (nV i+1)))) →
        (∀ i, ∃ vOld : Vbase i ⟶ F, vOld ≫ fCut = eV i ∧
          let fE := vOld ≫ fBase
          let Esel := pullback fE (Spec.map α)
          let Bsel := pullback (bV i ≫ fE) (Spec.map α)
          let eSel := pullback.fst fE (Spec.map α)
          IsIntegral Esel ∧ ((((JcenterSel.comap (eV i)).comap eSel).support.compl : Set ↥Esel).Nonempty) ∧
            IsIntegral Bsel) →
        ∀ (hC5b :
          ∃ (vE : ∀ i, Vbase i ⟶ F), (∀ i, vE i ≫ fCut = eV i) ∧
            let fE (i : ι) : Vbase i ⟶ Spec K := vE i ≫ fBase
            let Bsel (i : ι) : Scheme.{u} := pullback (bV i ≫ fE i) (Spec.map α)
            let gB (i : ι) : Bsel i ⟶ (JG i).subscheme := pullback.fst (bV i ≫ fE i) (Spec.map α)
            let rB (i : ι) := pullback.snd (bV i ≫ fE i) (Spec.map α)
            let _IB (i : ι) : (Bsel i).IdealSheafData := Ipre.comap ((gB i ≫ (JG i).subschemeι) ≫ G.toFirst ≫ c)
            let Mlocal (i : ι) : (Bsel i).Modules := (Scheme.Modules.pullback (gB i)).obj
              ((Scheme.Modules.pullback (JG i).subschemeι).obj Ltrue)
            let Esel (i : ι) : Scheme.{u} := pullback (fE i) (Spec.map α)
            let eSel (i : ι) : Esel i ⟶ Vbase i := pullback.fst (fE i) (Spec.map α)
            let Hsel (i : ι) : (Bsel i).IdealSheafData := (JH.comap (JG i).subschemeι).comap (gB i)
            ∃ (bSel : ∀ i, Bsel i ⟶ Esel i) (lE : ∀ i, Vbase i ⟶ Ei i) (eP : ∀ i, Ei i ≅ PPlane),
              (∀ i, IsPullback (gB i) (bSel i) (bV i) (eSel i) ∧
                OriginalFirstPlaneCoordinates
                  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                  (hI := hI) (avoid := avoid) (owns := owns) i (coords0 i) (hKer0 i) (eP i)) ∧
              let w (i : ι) := (eSel i ≫ lE i) ≫ (eP i).hom
              let β (i : ι) := nativeActualSelectedBetaDimension k (rB i) (bSel i) (w i) (Hsel i) (nV i)
              (∀ i, NativeCanonicalGammaJetComparison k (rB i) (Mlocal i) (FOwn i) (coords i) (hWeight i) (nV i)) ∧
              let γ (i : ι) :=
                let _ : (Bsel i).Over (Spec (CommRingCat.of k)) := ⟨rB i⟩
                finrank k (Cohomology (Mlocal i) 1)
              let cTrue (i : ι) : ℤ := (BiranII.jetLength (fun a : FOwn i => hWeight i a.val) : ℤ) -
                BiranII.tri (nV i) + β i - γ i
              (∀ i, finrank k (ker (nativeCentralVerticalMap k Isel Jsel Mcentral i)) = β i ∧
                (c₀ i : ℤ) = cTrue i ∧
                β i = finrank k (ker (atSites (fun a : FOwn i => hWeight i a.val)
                  (fun a : FOwn i => coords i a.val) (nV i))) ∧
                γ i = finrank k (Targets k (fun a : FOwn i => hWeight i a.val) ⧸
                  range (atSites (fun a : FOwn i => hWeight i a.val)
                    (fun a : FOwn i => coords i a.val) (nV i+1)))) ∧
              bestCorner (outerCount rFixed) cTrue Finset.univ ∅
                ((finrank k Γ(Mcentral,⊤) : ℤ) - ∑ i, (β i : ℤ))),
        ∃ (vE : ∀ i, Vbase i ⟶ F), (∀ i, vE i ≫ fCut = eV i) ∧
          let fE (i : ι) : Vbase i ⟶ Spec K := vE i ≫ fBase
          let Bsel (i : ι) : Scheme.{u} := pullback (bV i ≫ fE i) (Spec.map α)
          let gB (i : ι) : Bsel i ⟶ (JG i).subscheme := pullback.fst (bV i ≫ fE i) (Spec.map α)
          let rB (i : ι) := pullback.snd (bV i ≫ fE i) (Spec.map α)
          let _IB (i : ι) : (Bsel i).IdealSheafData := Ipre.comap ((gB i ≫ (JG i).subschemeι) ≫ G.toFirst ≫ c)
          let Mlocal (i : ι) : (Bsel i).Modules := (Scheme.Modules.pullback (gB i)).obj
            ((Scheme.Modules.pullback (JG i).subschemeι).obj Ltrue)
          let Esel (i : ι) : Scheme.{u} := pullback (fE i) (Spec.map α)
          let eSel (i : ι) : Esel i ⟶ Vbase i := pullback.fst (fE i) (Spec.map α)
          let Hsel (i : ι) : (Bsel i).IdealSheafData := (JH.comap (JG i).subschemeι).comap (gB i)
          (∀ i, IsIntegral (Esel i) ∧
            (((JcenterSel.comap (eV i)).comap (eSel i)).support.compl : Set ↥(Esel i)).Nonempty ∧ IsIntegral (Bsel i)) ∧
          ∃ (bSel : ∀ i, Bsel i ⟶ Esel i) (lE : ∀ i, Vbase i ⟶ Ei i) (eP : ∀ i, Ei i ≅ PPlane),
            (∀ i, IsPullback (gB i) (bSel i) (bV i) (eSel i) ∧
              OriginalFirstPlaneCoordinates
                (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                (hI := hI) (avoid := avoid) (owns := owns) i (coords0 i) (hKer0 i) (eP i)) ∧
            let w (i : ι) := (eSel i ≫ lE i) ≫ (eP i).hom
            let β (i : ι) := nativeActualSelectedBetaDimension k (rB i) (bSel i) (w i) (Hsel i) (nV i)
            (∀ i, NativeCanonicalGammaJetComparison k (rB i) (Mlocal i) (FOwn i) (coords i) (hWeight i) (nV i)) ∧
            let γ (i : ι) :=
              let _ : (Bsel i).Over (Spec (CommRingCat.of k)) := ⟨rB i⟩
              finrank k (Cohomology (Mlocal i) 1)
            let cTrue (i : ι) : ℤ := (BiranII.jetLength (fun a : FOwn i => hWeight i a.val) : ℤ) -
              BiranII.tri (nV i) + β i - γ i
            (∀ i, finrank k (ker (nativeCentralVerticalMap k Isel Jsel Mcentral i)) = β i ∧
              β i = finrank k (ker (atSites (fun a : FOwn i => hWeight i a.val)
                (fun a : FOwn i => P₀ i a.val) (nV i))) ∧
              γ i = finrank k (Targets k (fun a : FOwn i => hWeight i a.val) ⧸
                range (atSites (fun a : FOwn i => hWeight i a.val)
                  (fun a : FOwn i => P₀ i a.val) (nV i+1))) ∧
              (codim (range (selectedMovedTrace FOwn hWeight P₀ nV i)) : ℤ) = cTrue i) ∧
            bestCorner HOld cTrue Finset.univ ∅
              ((finrank k Γ(Mcentral,⊤) : ℤ) - ∑ i, (β i : ℤ)) := by
  classical
  intro sV S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC g sZero F fBase fCut L
    B cV J2 τV c Jv I₀ axis hGraph hReg hCut Istrict Inv JV JH qV fY Dline Vline Ltrue N₀ α hα hResidue hOpen hFlat
    fZ Zk a Isel Jsel Mcentral rZ overY overZ Ipre upre Mpre Ei Eabs ground Rold baseOld PP PPlane jL overOld
    finiteMarks fintypeMarks FOwn coords hWeight hFin rOld ePold eRold eTraceOld hGeomOld c₀ finOld rFixed Wsel hcW hBest
    Vbase eV JG bV JcenterSel hCount hC0 hNums hAll hC5b
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : Zk.Over (Spec (CommRingCat.of k)) := overZ
  let _ : Ipre.subscheme.Over (Spec (CommRingCat.of k)) := overOld
  let _ : ∀ i, Finite (Marks i) := finiteMarks
  let _ : ∀ i, Fintype (Marks i) := fintypeMarks
  let _ : Module.Finite k Γ(Mpre,⊤) := finOld
  obtain ⟨vE,hvE,bSel,lE,eP,hGeom,hGamma,hLocal,hCorner⟩ := hC5b
  refine ⟨vE,hvE,?_⟩
  intro fE Bsel gB rB IB Mlocal Esel eSel Hsel
  have hInt (i : ι) : IsIntegral (Esel i) ∧
      (((JcenterSel.comap (eV i)).comap (eSel i)).support.compl : Set ↥(Esel i)).Nonempty ∧
      IsIntegral (Bsel i) := by
    obtain ⟨vOld,hOld,hOldInt⟩ := hAll i
    have hCutClosed := actual_original_first_physical_label_lies_over_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i
    let _ := hCutClosed.1
    have heq : vOld = vE i := (cancel_mono _).mp (hOld.trans (hvE i).symm)
    subst vOld
    exact hOldInt
  refine ⟨hInt,bSel,lE,eP,hGeom,?_⟩
  intro w β
  refine ⟨hGamma,?_⟩
  intro γ cTrue
  refine ⟨?_,?_⟩
  · intro i
    obtain ⟨hK,hC,hLower,hUpper⟩ := hLocal i
    exact ⟨hK,hLower.trans (hNums i).1,hUpper.trans (hNums i).2,
      (congrArg (fun n : ℕ => (n : ℤ)) (hC0 i)).trans hC⟩
  · rw [← hCount]
    exact hCorner

end
end BiranII.OriginalSecondSelectedCentralFixedCornerTransportGivenC5b
