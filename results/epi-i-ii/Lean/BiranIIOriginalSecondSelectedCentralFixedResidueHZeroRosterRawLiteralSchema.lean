import BiranIIOriginalSecondSelectedCentralVerticalCanonicalHZeroRawLiteralSchema
import BiranIIOriginalSecondSelectedVerticalRosterIntegral
import BiranIINativeRationalPointFrameChoice

namespace BiranII.OriginalSecondSelectedCentralFixedResidueHZeroRoster.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open AlgebraicGeometry.Scheme.Modules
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

local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))



local notation "good" => (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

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

open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalSurfaceAffineLabel

local notation "Zb" => (BiranII.OriginalFirstCenterRelativeGlued.originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "za" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu za)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

open EPI.ActualOpenDualFrame Opposite


open BiranII.OriginalSecondHorizontalRegularAtlas
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport
open scoped BigOperators

local notation "proj₁" => (BiranII.OriginalFirstCenterRelativeGlued.originalFirstGluedToProduct
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondSelectedVerticalRosterIntegral
open BiranII.NativeRationalPointFrameChoice
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalSecondSelectedCentralVerticalCanonicalHZero
open BiranII.OriginalEntryCanonicalMarkedDirection
open TauCeti.AlgebraicGeometry.Scheme.Modules
set_option linter.unusedVariables false in
def literal_actual_original_second_selected_fixed_residue_HZero_roster_statement
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hEtBase : Etale (E.ι ≫ mu t))
    (hPoint : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E)
    (hProper : IsProper Pu)
    (hGood : E ≤ good t r M h0)
    (coords0 : ∀ i : ι, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer0 : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
        Ideal.span (Set.range fun a : Fin 2 => coords0 i (MvPolynomial.X a)))
    (hEtale0 : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coords0 i)))))
    [DecidableEq (Σ i, Marks i)]
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ)
    (dir : (Σ i, Marks i) → Fin 2 → k)
    (sV : Finset ι) (nV : ι → ℕ) (hAll : ∀ i, i ∈ sV)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) : Prop :=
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
      let axis (a : Σ i, Marks i) (j : Fin 2) : C := uE (algebraMap k R (dir a j))
      ∀ (_hGraph : ∀ a, ∃ φ : MvPolynomial (Fin 2) C →+* B a,
          J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧
          φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = (cV a).hom ∧ φ.Flat)
        (_hReg : ∀ (a : Σ i, Marks i) (n : ℕ),
        IsLeftRegular (Ideal.Quotient.mk ((J2 a) ^ n) (τV a)))
        (_hCut : ∀ a : Σ i, Marks i,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι),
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
        let Jsel (i : ι) : Zk.IdealSheafData := (Inv i).comap a
        let Mcentral := (Scheme.Modules.pullback a).obj N₀
        let rZ : Zk ⟶ Spec (CommRingCat.of k) := pullback.snd fZ (Spec.map α)
        ∀ i : ι,
          let rClosed : (Jsel i).subscheme ⟶ Spec (CommRingCat.of k) := (Jsel i).subschemeι ≫ rZ
          let finiteMarks : Finite (Marks i) := Finite.of_injective (fun a => (⟨i,a⟩ : Σ j, Marks j)) (by
            intro a b h
            exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          let fintypeMarks : Fintype (Marks i) := @Fintype.ofFinite (Marks i) finiteMarks
          let FOwn : Finset (Marks i) := (@Finset.univ (Marks i) fintypeMarks).filter (fun a : Marks i =>
            (⟨i,a⟩ : Σ j, Marks j) ∈ sH)
          let dmark : Marks i → Fin 2 → k := fun a =>
            originalEntryResidueDirection
              (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
              (hI := hI) (avoid := avoid) (owns := owns) i t r (M i a) (coords0 i) (hKer0 i)
          let coords : Marks i → k × k := fun a => (dmark a 0,dmark a 1)
          let Mclosed := (Scheme.Modules.pullback (Jsel i).subschemeι).obj Mcentral
          BiranII.OriginalSecondSelectedCentralVerticalCanonicalHZero.RawLiteralTail.expectedRawHZeroTail k rClosed Mclosed FOwn coords
            (fun a => nH ⟨i,a⟩) (nV i)
end
end BiranII.OriginalSecondSelectedCentralFixedResidueHZeroRoster.Literal
