import BiranIINativeOriginalDncOuterSelectedGeometry
import BiranIINativeDncPrimitivePicReadback
import BiranIIActualOriginalMarkedStagePicardGeneration

/-! Original II Prop2.1 actual old selected component, all primitive
Picard classes. The actual geometry was proved separately for this
same selected closed component and named marks. This direct caller
uses exactly that isomorphism, true original marked Cartier proofs,
and the thin native primitive Picard equalities. No new assumed
geometry or altered theorem scope. -/
namespace BiranII.NativeOriginalDncOuterPrimitivePic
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
open BiranII.OriginalSecondRelativeReesPhysicalCutOffChart
open BiranII.OriginalSecondCenterPhysicalParameterZeroCover


open BiranII.OriginalFirstStrictSurfacePhysicalOffCenter
open BiranII.OriginalSecondRelativeReesPhysicalCutOffIso
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalAbsoluteFirstCenterCover

local notation "z₀" => (BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondCutStrictSurfaceIdentity BiranII.SelectedClosedVerticalScalar
open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalSecondSelectedCentralStrictSurface
open BiranII.OriginalFirstPhysicalSelectedStrictSurface

open BiranII.OriginalSecondSelectedStrictSurfacePrebase
open BiranII.OriginalSecondSelectedStrictHorizontalUnit
open BiranII.NativeOriginalFirstStrictOfficialBlowup
open BiranII.OriginalFirstPrebaseStrictWeightedLineOverBase
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterRelativeGlued
open AlgebraicGeometry.Scheme.IdealSheafData

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj₁" => (originalFirstGluedToProduct
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "za" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu za)
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

open BiranII.NativeOriginalDncOuterSelectedGeometry
open BiranII.NativeDncPrimitivePicReadback
open BiranII.JointOrdinary
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

theorem actual_native_original_dnc_outer_primitive_pic
    [Finite (Σ i, Marks i)] [IsIntegral Y] [SmoothOfRelativeDimension 2 π] [IsProper π]
    (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun b : Fin 2 => coord i (MvPolynomial.X b)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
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
      let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
      let F : Scheme.{u} := pullback pE sZero
      let fCut : F ⟶ X' := pullback.fst pE sZero
      let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let Vgen (i : ι) : (Zb).IdealSheafData :=
        ((BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
          (π := π) (p := p) (hbase := hbase) i).ker).comap proj₁
      let Hgen (a : Σ i, Marks i) : G.obj.IdealSheafData := (qE a).ker.comap G.toFirst
      let c : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let qV : G.obj ⟶ Zb := G.toFirst ≫ c
      let fY : G.obj ⟶ Y := qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
      let fBase := pullback.snd pE sZero
      let Ipre := originalFirstPrebaseStrictSurfaceImageIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns)
      let I₀ := Ipre.comap (fCut ≫ c)
      let gK : CommRingCat.of k ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
          ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
      ∀ (α : K ⟶ CommRingCat.of k), gK ≫ α = 𝟙 (CommRingCat.of k) →
      let b := L.toFirstZero
      let fZ := b ≫ fBase
      let Zk := pullback fZ (Spec.map α)
      let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
      let Isel := (I₀.comap b).comap a
      let jS : Isel.subscheme ⟶ G.obj := Isel.subschemeι ≫ a ≫ L.toTotal
      let J : Y.IdealSheafData := ⨅ i, (p i).ker
      let β := J.blowupToBase
      ∀ (hV : ∀ i, (Vgen i).IsEffectiveCartier) (hH : ∀ a, (Hgen a).IsEffectiveCartier),
        ∃ (hCart : ∀ i, ((p i).ker.comap β).IsEffectiveCartier)
          (e : Isel.subscheme ≅ J.blowup),
          e.hom ≫ β = jS ≫ fY ∧
          e.hom ≫ β ≫ π = Isel.subschemeι ≫ pullback.snd fZ (Spec.map α) ∧
          (∀ B : LineBundleClass Y,
            LineBundleClass.pullback jS (LineBundleClass.pullback fY B) =
              LineBundleClass.pullback e.hom (LineBundleClass.pullback β B)) ∧
          (∀ a, LineBundleClass.pullback jS (mk (hH a).toInvertibleSheaf) = 1) ∧
          ∀ i, LineBundleClass.pullback jS
            (LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf)) =
              LineBundleClass.pullback e.hom (mk (hCart i).toInvertibleSheaf) := by
  classical
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L
    Vgen Hgen c qV fY fBase Ipre I₀ gK α hα b fZ Zk a Isel jS J β hV hH
  obtain ⟨e,hBase,hGround,hUnit,hIdeal⟩ :=
    actual_native_original_dnc_outer_selected_geometry
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale t r M h0 E
      V hOwn hOther α hα
  let _ : Fintype ι := Fintype.ofFinite ι
  have hDistinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)) := by
    intro i j hij
    by_contra hne
    have hx : p j (⊥ : PrimeSpectrum k) ∈ Set.range (v i) :=
      owns i ⟨(⊥ : PrimeSpectrum k),hij⟩
    exact Set.disjoint_left.mp (avoid i j (Ne.symm hne)) hx ⟨(⊥ : PrimeSpectrum k),rfl⟩
  obtain ⟨hCart,_hPic⟩ := actual_original_marked_stage_picard_generation π p hbase hDistinct
  refine ⟨hCart,e,hBase,hGround,?_,?_,?_⟩
  · intro B
    calc
      _ = LineBundleClass.pullback (jS ≫ fY) B :=
        LineBundleClass.pullback_comp jS fY B
      _ = LineBundleClass.pullback (e.hom ≫ β) B :=
        congrArg (fun g : Isel.subscheme ⟶ Y => LineBundleClass.pullback g B) hBase.symm
      _ = _ := (LineBundleClass.pullback_comp e.hom β B).symm
  · intro a0
    obtain ⟨eU⟩ := hUnit a0
    exact actual_native_cartier_pullback_class_unit jS (Hgen a0) (hH a0) eU
  · intro i
    calc
      _ = LineBundleClass.pullback (jS ≫ qV) (mk (hV i).toInvertibleSheaf) :=
        LineBundleClass.pullback_comp _ _ _
      _ = _ := actual_native_cartier_pullback_class_via_iso (jS ≫ qV) e
        (Vgen i) ((p i).ker.comap β) (hV i) (hCart i) (hIdeal i)

end
end BiranII.NativeOriginalDncOuterPrimitivePic
