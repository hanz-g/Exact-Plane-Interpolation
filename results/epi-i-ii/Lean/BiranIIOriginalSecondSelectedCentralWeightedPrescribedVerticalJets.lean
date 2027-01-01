import BiranIIOriginalSecondSelectedCentralWeightedVerticalRestriction
import BiranIIOriginalSecondSelectedAttachingPrescribedJetDefect
import BiranIIOriginalSecondSelectedVerticalPrescribedUpperJetSections

/-! Actual original §2.1 and degree zero of §3 over the selected field k.
This is the same D₀ / horizontal / vertical tensor L pulled to the exact
selected K→k fiber; no other component of Spec K enters the equalizer. -/
namespace BiranII.OriginalSecondSelectedCentralWeightedPrescribedVerticalJets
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
theorem actual_original_second_selected_central_weighted_prescribed_vertical_jets
    [Finite (Σ i, Marks i)] [IsSeparated π]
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
    (sV : Finset ι) (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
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
        (_hResidue : Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r)),
        let fZ := L.toFirstZero ≫ fBase
        let Zk : Scheme.{u} := pullback fZ (Spec.map α)
        let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
        IsOpenImmersion a ∧
        let Isel : Zk.IdealSheafData := Istrict.comap a
        let Jsel (i : ι) : Zk.IdealSheafData := (Inv i).comap a
        let Mcentral : Zk.Modules := (Scheme.Modules.pullback a).obj N₀
        let rZ := pullback.snd fZ (Spec.map α)
        HasNativeCofinalFrames Mcentral ∧
        SelectedClosedLineEqualizer Isel Jsel Mcentral ∧
        ∀ i : ι,
          let Vbase : Scheme.{u} := (Jv i).subscheme
          let eV : Vbase ⟶ X' := (Jv i).subschemeι
          let JG := (Jv i).comap G.toFirst
          let bV : JG.subscheme ⟶ Vbase :=
            ((Jv i).comapIso G.toFirst).hom ≫ pullback.snd G.toFirst eV
          ∀ (vE : Vbase ⟶ F) (_hvE : vE ≫ fCut = eV),
          let fE : Vbase ⟶ Spec K := vE ≫ fBase
          let Bsel : Scheme.{u} := pullback (bV ≫ fE) (Spec.map α)
          let gB : Bsel ⟶ JG.subscheme := pullback.fst (bV ≫ fE) (Spec.map α)
          let rB := pullback.snd (bV ≫ fE) (Spec.map α)
          let IB : Bsel.IdealSheafData := (strictI).comap ((gB ≫ JG.subschemeι) ≫ G.toFirst ≫ c)
          let Mlocal : Bsel.Modules := (Scheme.Modules.pullback gB).obj
            ((Scheme.Modules.pullback JG.subschemeι).obj Ltrue)
          ∃ (eB : Bsel ≅ (Jsel i).subscheme)
              (eR : IB.subscheme ≅ (Isel ⊔ Jsel i).subscheme),
            eB.hom ≫ (Jsel i).subschemeι ≫ a ≫ L.toTotal = gB ≫ JG.subschemeι ∧
            eB.hom ≫ (Jsel i).subschemeι ≫ rZ = rB ∧
            IB = Isel.comap (eB.hom ≫ (Jsel i).subschemeι) ∧
            eR.hom ≫ (Isel ⊔ Jsel i).subschemeι =
              IB.subschemeι ≫ eB.hom ≫ (Jsel i).subschemeι ∧
            IB.subschemeι ≫ eB.hom =
              eR.hom ≫ Scheme.IdealSheafData.inclusion (show Jsel i ≤ Isel ⊔ Jsel i from le_sup_right) ∧
            ActualCentralVerticalRestrictionSquare k rZ rB Isel (Jsel i) IB Mcentral Mlocal ∧
            (i ∈ sV →
              let _ : Finite (Marks i) := Finite.of_injective
                (fun a => (⟨i,a⟩ : Σ j, Marks j)) (by
                  intro a b h
                  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
              let _ : Fintype (Marks i) := Fintype.ofFinite (Marks i)
              let FOwn : Finset (Marks i) := Finset.univ.filter (fun a =>
                (⟨i,a⟩ : Σ j, Marks j) ∈ sH)
              let Esel : Scheme.{u} := pullback fE (Spec.map α)
              let eSel : Esel ⟶ Vbase := pullback.fst fE (Spec.map α)
              let rS := pullback.snd fE (Spec.map α)
              let Ei : Scheme.{u} := pullback uY (p i)
              let Eabs : Ei ⟶ Zb := emb i
              let ground := pullback.snd uY (p i)
              let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
              let PPlane : Scheme.{u} := Proj PP
              let Hsel : Bsel.IdealSheafData := (JH.comap JG.subschemeι).comap gB
              let Jbase : X'.IdealSheafData := ∏ a ∈ sH, (qE a).ker ^ nH a
              let Ksel : Esel.IdealSheafData := (Jbase.comap eV).comap eSel
              NativeCanonicalUpperJetSections k rB Mlocal FOwn
                (fun a => (dir ⟨i,a⟩ 0,dir ⟨i,a⟩ 1)) (fun a => nH ⟨i,a⟩) (nV i) ∧
              ∃ (bSel : Bsel ⟶ Esel) (lE : Vbase ⟶ Ei) (eP : Ei ≅ PPlane)
                (mZero : ∀ _a : Σ j, Marks j, Spec K ⟶ F)
                (mOwn : Marks i → (Spec K ⟶ Vbase))
                (mSel : Marks i → (Spec (CommRingCat.of k) ⟶ Esel)),
                IsPullback gB bSel bV eSel ∧
                BiranII.OriginalFirstPlaneCoordinateWitness.OriginalFirstPlaneCoordinates
                  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                  (hI := hI) (avoid := avoid) (owns := owns) i (coords0 i) (hKer0 i) eP ∧
                eP.hom ≫ Proj.toSpecCoeff (R := k) PP = ground ∧
                JG.subschemeι ≫ qV = (bV ≫ lE) ≫ Eabs ∧
                IsIso ((eSel ≫ lE) ≫ eP.hom) ∧
                ((eSel ≫ lE) ≫ eP.hom) ≫ Proj.toSpecCoeff (R := k) PP = rS ∧
                (∀ a, IsPullback (mZero a) sZero fCut (qE a) ∧ mZero a ≫ fBase = 𝟙 (Spec K) ∧
                  IsClosedImmersion (mZero a)) ∧
                (∀ a, mOwn a ≫ vE = mZero ⟨i,a⟩ ∧ mOwn a ≫ (vE ≫ fBase) = 𝟙 (Spec K) ∧
                  IsClosedImmersion (mOwn a)) ∧
                (∀ a, IsPullback (mSel a) (Spec.map α) eSel (mOwn a) ∧
                  mSel a ≫ rS = 𝟙 (Spec (CommRingCat.of k)) ∧ IsClosedImmersion (mSel a) ∧
                  (mSel a).ker = (mOwn a).ker.comap eSel) ∧
                Ksel = (∏ a ∈ FOwn, (mSel a).ker ^ nH ⟨i,a⟩) ∧
                Pairwise (fun a b : Marks i => Disjoint (((mSel a).ker).support : Set ↥Esel)
                  (((mSel b).ker).support : Set ↥Esel)) ∧

                let dmark : Marks i → Fin 2 → k := fun a => dir ⟨i,a⟩
                let coords : Marks i → k × k := fun a => (dmark a 0,dmark a 1)
                let w := (eSel ≫ lE) ≫ eP.hom
                (∀ a, mSel a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
                  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (EPIOneMarkedRees.markCoordinate (coords a)))) ≫ xZeroParameterization k) ∧
                NativeAttachingJetDefectComparison k rB bSel w Hsel IB Mlocal FOwn coords
                  (fun a => nH ⟨i,a⟩) (nV i) ((eSel ≫ lE) ≫ Eabs = (eSel ≫ eV) ≫ c)) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC g sZero F fBase fCut L
    B cV J2 τV c Jv I₀ axis hGraph hReg hCut Istrict Inv JV JH qV fY Dline Vline Ltrue N₀ α hα hResidue
  have hCoordinates : ∀ i : ι, ∃ coord : MvPolynomial (Fin 2) k →ₐ[k] A i,
      (RingHom.ker (AlgHom.toRingHom (ρi i)) =
        Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) ∧
      Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord))) :=
    fun i => ⟨coords0 i,hKer0 i,hEtale0 i⟩
  have hGraphThin : ∀ a, ∃ φ : MvPolynomial (Fin 2) C →+* B a,
      J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ := by
    intro a
    obtain ⟨φ,hJ,_hCoeff,_hFlat⟩ := hGraph a
    exact ⟨φ,hJ⟩
  obtain ⟨hOpen,hFrame,hEq,hEach⟩ :=
    BiranII.OriginalSecondSelectedCentralWeightedVerticalRestriction.actual_original_second_selected_central_weighted_vertical_restrictions_on_residue
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hEtBase hPoint hProper hCoordinates
      sH nH dir sV nV D₀ hD₀ V hOwn hOther hGraphThin hReg hCut α hα hResidue
  intro fZ Zk a
  refine ⟨hOpen,?_⟩
  intro Isel Jsel Mcentral rZ
  refine ⟨hFrame,hEq,?_⟩
  intro i Vbase eV JG bV vE hvE fE Bsel gB rB IB Mlocal
  obtain ⟨eB,eR,hAmb,hGround,hIB,hR,hTri,hSq⟩ := hEach i vE hvE
  refine ⟨eB,eR,hAmb,hGround,hIB,hR,hTri,hSq,?_⟩
  intro hi finiteMarks fintypeMarks FOwn Esel eSel rS Ei Eabs ground PP PPlane Hsel Jbase Ksel
  let _ : Finite (Marks i) := finiteMarks
  let _ : Fintype (Marks i) := fintypeMarks
  obtain ⟨α',_hα',hPoint',hOpen',hFlat'⟩ :=
    BiranII.OriginalSelectedParameterZeroResidueFlat.actual_original_selected_parameter_zero_residue_is_open_if_etale
      t r E h0 hEtBase hPoint
  let _ : IsClosedImmersion (Spec.map jC) :=
    IsClosedImmersion.spec_of_surjective jC Ideal.Quotient.mk_surjective
  let _ : Mono (sZero ≫ E.ι) := by
    change Mono ((Spec.map jC ≫ E.toScheme.isoSpec.inv) ≫ E.ι)
    infer_instance
  have hαeq : α' = α :=
    Spec.map_injective ((cancel_mono (sZero ≫ E.ι)).mp (hPoint'.trans hResidue.symm))
  have hOpenα : IsOpenImmersion (Spec.map α) :=
    Eq.mp (congrArg (fun x : K ⟶ CommRingCat.of k => IsOpenImmersion (Spec.map x)) hαeq) hOpen'
  have hFlatα : Flat (Spec.map α) :=
    Eq.mp (congrArg (fun x : K ⟶ CommRingCat.of k => Flat (Spec.map x)) hαeq) hFlat'
  refine ⟨?_,?_⟩
  · exact actual_original_selected_vertical_prescribed_upper_jet_sections
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E i hEtBase hPoint hGood
      sH nH dir D₀ hD₀ sV nV hi (coords0 i) (hKer0 i) (hEtale0 i) hr (fun a j => hAxes ⟨i,a⟩ j)
      V hOwn hOther (fun a n => hReg ⟨i,a⟩ n) hCut hGraph α hOpenα hFlatα vE hvE hα hResidue
  · exact actual_original_selected_attaching_prescribed_jet_defect
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E i hEtBase hPoint hGood
      sH nH dir D₀ hD₀ sV nV hi (coords0 i) (hKer0 i) (hEtale0 i) hr (fun a j => hAxes ⟨i,a⟩ j)
      V hOwn hOther (fun a n => hReg ⟨i,a⟩ n) hCut hGraph α hOpenα hFlatα vE hvE hα hResidue

end
end BiranII.OriginalSecondSelectedCentralWeightedPrescribedVerticalJets
