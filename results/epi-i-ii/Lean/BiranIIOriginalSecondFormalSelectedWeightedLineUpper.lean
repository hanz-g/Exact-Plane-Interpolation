import BiranIIOriginalSecondSelectedCentralWeightedSectionsFinite
import BiranIIOriginalSecondFormalTotalIntegral
import BiranIINativeFormalSelectedPhysicalCutUpper
import BiranIIOriginalSecondPhysicalFamilyProper
/-! Actual original §2.1 and degree zero of §3 over the selected field k.
This is the same D₀ / horizontal / vertical tensor L pulled to the exact
selected K→k fiber; no other component of Spec K enters the equalizer. -/
namespace BiranII.OriginalSecondFormalSelectedWeightedLineUpper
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

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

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
open BiranII.NativeCentralMultiSeam BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativePushforwardGlobalSectionsCokernel
open AlgebraicGeometry.Scheme.Modules
/-! Same selected original family and all original labels (including zero old weights): actual
corner inequality over k. Every local Bsel is the actual selected pullback, and bSel,w are the
actual canonical marked plane arrows. Here δ is the ordered jet cokernel. The comparison with
derived H¹ is a separate step. -/
/-! Exact derived central-fibre lower corner. Keep the one original selected family, its actual
local Bsel/L and actual old-line restriction map. Convert the ordered jet defect δ to the true
native H¹ of the SAME actual Mlocal over the SAME actual rB; no witness b/w comparison is needed
because the gamma result has neither. -/
open BiranII.OriginalSecondSelectedStrictWeightedLine
open BiranII.NativeCentralVerticalFiniteFromUpper BiranII.NativeCentralSectionsFinite
open BiranII.NativeIsoGroundGlobalSections BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.OriginalFirstPlaneCoordinateWitness BiranII.ProjectiveLabelledHyperplaneMap
open EPI.ActualSiteTensorSection
open BiranII Module LinearMap
open BiranII.OriginalSecondSelectedCentralWeightedSectionsFinite BiranII.OriginalSecondFormalTotalIntegral
open BiranII.NativeFormalSelectedPhysicalCutUpper BiranII.OriginalSecondPhysicalFamilyProper
open BiranII.OriginalSecondPhysicalFamilyFlat BiranII.NativeCofinalSiteTensorFrame
theorem actual_original_second_formal_selected_weighted_line_upper
    [Finite (Σ i, Marks i)] [IsSeparated π] [IsIntegral Y] [Fintype ι] [DecidableEq ι] [Infinite k]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hEtBase : Etale (E.ι ≫ mu t))
    (hPoint : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E)
    (hProper : IsProper Pu)
    (hY : IsProper π)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hlParameter : (l ≫ E.ι) ≫ mu t = Spec.map
      (CommRingCat.ofHom (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)))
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
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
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
          φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = (cV a).hom ∧ φ.Etale ∧ φ.Flat)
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
        (_hOpen : IsOpenImmersion (Spec.map α)) (_hFlat : Flat (Spec.map α))
        (_hlResidue : Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k)) ≫ l =
          Spec.map α ≫ sZero),
        let fZ := L.toFirstZero ≫ fBase
        let Zk : Scheme.{u} := pullback fZ (Spec.map α)
        let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
        let _Isel : Zk.IdealSheafData := Istrict.comap a
        let _Jsel (i : ι) : Zk.IdealSheafData := (Inv i).comap a
        let Mcentral : Zk.Modules := (Scheme.Modules.pullback a).obj N₀
        let rZ := pullback.snd fZ (Spec.map α)
        let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
        let _ : Zk.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
        let Ipre := strictI
        let upre := Ipre.subschemeι ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let Mpre : Ipre.subscheme.Modules := siteTensor
          ((Scheme.Modules.pullback upre).obj D₀) ((Scheme.Modules.pullback Ipre.subschemeι).obj JV.sheaf)
        let _ : Ipre.subscheme.Over (Spec (CommRingCat.of k)) := ⟨upre ≫ π⟩
        let Kη := FractionRing (PowerSeries k)
        let gη := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) Kη)) ≫ l
        let Gη := CategoryTheory.Limits.pullback (G.toFirst ≫ pE) gη
        let _ : Gη.Over (Spec (CommRingCat.of Kη)) := ⟨pullback.snd (G.toFirst ≫ pE) gη⟩
        IsIntegral Ipre.subscheme → Module.Finite k Γ(Mpre,⊤) →
          Module.Finite Kη Γ((Scheme.Modules.pullback (pullback.fst (G.toFirst ≫ pE) gη)).obj Ltrue,⊤) ∧
          Module.finrank Kη Γ((Scheme.Modules.pullback (pullback.fst (G.toFirst ≫ pE) gη)).obj Ltrue,⊤) ≤
            Module.finrank k Γ(Mcentral,⊤) := by
  classical
  intro sV S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC g sZero F fBase fCut L
    B cV J2 τV c Jv I₀ axis hGraph hReg hCut Istrict Inv JV JH qV fY Dline Vline Ltrue N₀ α hα hResidue hOpen hFlat hlResidue
    fZ Zk a Isel Jsel Mcentral rZ overY overZ Ipre upre Mpre overOld Kη gη Gη overη hOldInt hFin
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : Zk.Over (Spec (CommRingCat.of k)) := overZ
  let _ : Ipre.subscheme.Over (Spec (CommRingCat.of k)) := overOld
  let _ : Gη.Over (Spec (CommRingCat.of Kη)) := overη
  let _ : IsIntegral Ipre.subscheme := hOldInt
  have hGraphThin (a : Σ i, Marks i) : ∃ φ : MvPolynomial (Fin 2) C →+* B a,
      J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ := by
    obtain ⟨φ,hφ,_hCoeffs,_hEt,_hFlat⟩ := hGraph a
    exact ⟨φ,hφ⟩
  have hGraphFlat (a : Σ i, Marks i) : ∃ φ : MvPolynomial (Fin 2) C →+* B a,
      J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧
      φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = (cV a).hom ∧ φ.Flat := by
    obtain ⟨φ,hφ,hCoeffs,_hEt,hFlat⟩ := hGraph a
    exact ⟨φ,hφ,hCoeffs,hFlat⟩
  have hGraphEtale (a : Σ i, Marks i) : ∃ φ : MvPolynomial (Fin 2) C →+* B a,
      (Jcenter t r M E).ideal (V a) = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧ φ.Etale := by
    obtain ⟨φ,hφ,_hCoeffs,hEt,_hFlat⟩ := hGraph a
    exact ⟨φ,hφ,hEt⟩
  have hH := actual_original_second_horizontal_weighted_ideal_regular_atlas
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E sH nH dir V hOwn hOther hGraphThin
  have hV := actual_original_first_weighted_vertical_global_atlas
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) sV nV
  have hDf := pullback_hasNativeCofinalFrames fY D₀ hD₀
  have hVf := pullback_hasNativeCofinalFrames qV JV.sheaf (ideal_hasNativeCofinalFrames JV hV)
  have hHf := ideal_hasNativeCofinalFrames JH hH
  have hHV := actual_site_tensor_has_native_cofinal_frames JH.sheaf Vline hHf hVf
  have hM : HasNativeCofinalFrames Ltrue :=
    actual_site_tensor_has_native_cofinal_frames Dline
      (TauCeti.SheafOfModules.tensorProduct G.obj.sheaf JH.sheaf Vline) hDf hHV
  have hProperG : IsProper (G.toFirst ≫ pE) :=
    (actual_original_second_total_and_cut_are_proper_over_parameter
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) coords0 hEtale0 hY t r M h0 E V hOwn hOther
      (fun a => by obtain ⟨φ,hφ⟩ := hGraphThin a; exact ⟨axis a,φ,hφ⟩)).1
  have hFlatG : Flat (G.toFirst ≫ pE) :=
    (actual_original_second_physical_family_flat
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hEtBase V hOwn hOther).1
  let _ : IsProper (G.toFirst ≫ pE) := hProperG
  let _ : Flat (G.toFirst ≫ pE) := hFlatG
  let _ : Etale (E.ι ≫ mu t) := hEtBase
  obtain ⟨_,hInt,hIntGeneric⟩ := actual_original_second_formal_total_integral
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E l hlParameter
    V hOwn hOther axis hGraphEtale
  obtain ⟨eX,_hX,_hGround,_eM⟩ := actual_original_second_selected_strict_weighted_line
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E sH nH dir sV nV D₀ hD₀
      V hOwn hOther hGraphThin α hα
  have hZne : Nonempty Zk := ⟨Isel.subschemeι (eX.inv (Classical.choice (inferInstance : Nonempty Ipre.subscheme)))⟩
  have hZfin : Module.Finite k Γ(Mcentral,⊤) :=
    actual_original_second_selected_central_weighted_sections_finite
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hEtBase hPoint hProper hGood
      coords0 hKer0 hEtale0 sH nH dir hr hAxes nV D₀ hD₀ V hOwn hOther
      hGraphFlat hReg hCut α hα hResidue hOpen hFlat hFin
  exact actual_native_formal_selected_physical_cut_upper k G.toFirst pE K sZero L α l hlResidue
    Ltrue hM hZne hInt hIntGeneric hZfin

end
end BiranII.OriginalSecondFormalSelectedWeightedLineUpper
