import BiranIIOriginalSecondSelectedCentralFixedResidueFramed
import BiranIIOriginalSecondSelectedCentralVerticalRestriction

/-! Actual original §2.1 and degree zero of §3 over the selected field k.
This is the same D₀ / horizontal / vertical tensor L pulled to the exact
selected K→k fiber; no other component of Spec K enters the equalizer. -/
namespace BiranII.OriginalSecondSelectedCentralWeightedVerticalRestriction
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
theorem actual_original_second_selected_central_weighted_vertical_restrictions_on_residue
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hEtBase : Etale (E.ι ≫ mu t))
    (hPoint : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E)
    (hProper : IsProper Pu)
    (hCoordinates : ∀ i : ι, ∃ coord : MvPolynomial (Fin 2) k →ₐ[k] A i,
      (RingHom.ker (AlgHom.toRingHom (ρi i)) =
        Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) ∧
      Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord))))
    [DecidableEq (Σ i, Marks i)]
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ)
    (dir : (Σ i, Marks i) → Fin 2 → k)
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
          J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ)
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
            ActualCentralVerticalRestrictionSquare k rZ rB Isel (Jsel i) IB Mcentral Mlocal := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC g sZero F fBase fCut L
    B cV J2 τV c Jv I₀ axis hGraph hReg hCut Istrict Inv JV JH qV fY Dline Vline Ltrue N₀ α hα hResidue
  obtain ⟨hOpen,hFrame,hEq⟩ :=
    BiranII.OriginalSecondSelectedCentralFixedResidueFramed.actual_original_second_selected_central_weighted_framed_equalizer_on_residue
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hEtBase hPoint hProper hCoordinates
      sH nH dir sV nV D₀ hD₀ V hOwn hOther hGraph hReg hCut α hα hResidue
  intro fZ Zk a
  refine ⟨hOpen,?_⟩
  intro Isel Jsel Mcentral rZ
  refine ⟨hFrame,hEq,?_⟩
  intro i Vbase eV JG bV vE hvE fE Bsel gB rB IB Mlocal
  exact actual_original_second_selected_central_vertical_restriction
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i V hOwn hOther α vE hvE Ltrue hFrame

end
end BiranII.OriginalSecondSelectedCentralWeightedVerticalRestriction
