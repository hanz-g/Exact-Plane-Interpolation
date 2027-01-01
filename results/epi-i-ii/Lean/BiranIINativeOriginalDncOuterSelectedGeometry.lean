import BiranIIOriginalSecondSelectedStrictSurfacePrebase
import BiranIIOriginalSecondSelectedStrictHorizontalUnit
import BiranIIOriginalFirstPrebaseStrictWeightedLineOverBase
import BiranIINativeOriginalFirstStrictOfficialBlowup

/-! Geometric half of the original II Prop2.1 actual old selected
component restriction: the original selected closed component is
identified with the official blowup of the same original marked
surface over both Y and the same selected field. Every individual
vertical inverse-image ideal equality is kept, as is the actual
native module-unit restriction of each horizontal ideal. No Picard
formation or arithmetic is mixed into this dependent construction. -/
namespace BiranII.NativeOriginalDncOuterSelectedGeometry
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

theorem actual_native_original_dnc_outer_selected_geometry
    [Finite (Σ i, Marks i)] [IsSeparated π]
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
      ∃ e : Isel.subscheme ≅ J.blowup,
        e.hom ≫ β = jS ≫ fY ∧
        e.hom ≫ β ≫ π = Isel.subschemeι ≫ pullback.snd fZ (Spec.map α) ∧
        (∀ a, Nonempty ((Scheme.Modules.pullback jS).obj (Hgen a).sheaf ≅
          SheafOfModules.unit Isel.subscheme.ringCatSheaf)) ∧
        ∀ i, (Vgen i).comap (jS ≫ qV) = ((p i).ker.comap β).comap e.hom := by
  classical
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L
    Vgen Hgen c qV fY fBase Ipre I₀ gK α hα b fZ Zk a Isel jS J β
  obtain ⟨l,e0,hl,hProj,hGround⟩ := actual_original_second_selected_strict_surface_prebase
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E V hOwn hOther α hα
  let f : (Zb) ⟶ Y := proj₁ ≫ pullback.fst π (originalParameterProjection k)
  let upre : Ipre.subscheme ⟶ Y := Ipre.subschemeι ≫ f
  obtain ⟨e1,hBase1,_hIdeals⟩ :=
    actual_native_original_first_strict_official_blowup
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale
  let e : Isel.subscheme ≅ J.blowup := e0 ≪≫ e1
  have hUp : e.hom ≫ β = e0.hom ≫ upre := by
    change (e0.hom ≫ e1.hom) ≫ β = _
    exact (Category.assoc _ _ _).trans (congrArg (e0.hom ≫ ·) hBase1)
  have hs : jS ≫ qV = e0.hom ≫ Ipre.subschemeι := by
    calc
      _ = Isel.subschemeι ≫ a ≫ (L.toTotal ≫ G.toFirst) ≫ c := by simp only [jS,qV,Category.assoc]
      _ = Isel.subschemeι ≫ a ≫ (b ≫ fCut) ≫ c :=
        congrArg (fun g => Isel.subschemeι ≫ a ≫ g ≫ c) L.cartesian.w
      _ = _ := by simpa only [Category.assoc] using hProj.symm
  have hRead : jS ≫ fY = e0.hom ≫ upre := by
    change jS ≫ (qV ≫ f) = e0.hom ≫ (Ipre.subschemeι ≫ f)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) hs).trans (Category.assoc _ _ _))
  have hY := actual_original_first_prebase_absolute_zero_to_surface_readback
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hU : l ≫ uY = upre := by
    rw [hY]
    calc
      _ = (l ≫ m₀) ≫ f := by simp only [f,Category.assoc]
      _ = _ := congrArg (· ≫ f) hl
  have huG : uY ≫ π = pullback.snd Pu za :=
    (actual_original_first_prebase_surface_zero_section_cartesian π).lift_snd _ _ _
  have hPre : upre ≫ π = l ≫ pullback.snd Pu za := by
    rw [← hU,Category.assoc,huG]
  have hGr : e.hom ≫ β ≫ π = Isel.subschemeι ≫ pullback.snd fZ (Spec.map α) := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ π) hUp).trans ((Category.assoc _ _ _).trans
        ((congrArg (e0.hom ≫ ·) hPre).trans hGround)))
  refine ⟨e,hUp.trans hRead.symm,hGr,?_,?_⟩
  · intro a0
    have hUnit := actual_original_second_selected_strict_horizontal_unit
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E
      ({a0} : Finset (Σ i, Marks i)) (fun _ => 1) V hOwn hOther α
    simpa only [Finset.prod_singleton,pow_one,Hgen] using hUnit
  · intro i
    have hOld := actual_original_first_prebase_strict_weight_ideal_comap
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) ({i} : Finset ι) (fun _ => 1)
    have hOld' : (Vgen i).comap Ipre.subschemeι = (p i).ker.comap upre := by
      simpa only [Finset.prod_singleton,pow_one,Vgen] using hOld
    calc
      _ = (Vgen i).comap (e0.hom ≫ Ipre.subschemeι) :=
        congrArg (fun g : Isel.subscheme ⟶ (Zb) => (Vgen i).comap g) hs
      _ = ((Vgen i).comap Ipre.subschemeι).comap e0.hom :=
        Scheme.IdealSheafData.comap_comp (Vgen i) e0.hom Ipre.subschemeι
      _ = ((p i).ker.comap upre).comap e0.hom :=
        congrArg (fun D : Ipre.subscheme.IdealSheafData => D.comap e0.hom) hOld'
      _ = (p i).ker.comap (e0.hom ≫ upre) :=
        (Scheme.IdealSheafData.comap_comp (p i).ker e0.hom upre).symm
      _ = (p i).ker.comap (e.hom ≫ β) :=
        congrArg (fun g : Isel.subscheme ⟶ Y => (p i).ker.comap g) hUp.symm
      _ = _ := Scheme.IdealSheafData.comap_comp (p i).ker e.hom β

end
end BiranII.NativeOriginalDncOuterSelectedGeometry
