import BiranIIOriginalSecondCutStrictSurfaceIdentity
import BiranIIOriginalFirstPhysicalCrossingChart

/-! Every point of the actual strict surface lying in an original axis-pivot
chart remains in the genuine off-center lift of that same chart on the
named second physical cut. The structural projection remains literal and
the comparison is étale over its original scalar-changed node model. -/
namespace BiranII.OriginalSecondPhysicalOffCenterCrossingChart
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


open BiranII.OriginalFirstPhysicalCrossingChart BiranII.OriginalFirstPrebaseActualCrossingInOriginalFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter
open BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalFirstPrebaseActualAxisChartBundle BiranII.OriginalFirstPrebaseActualCrossingBundle
open BiranII.OriginalFirstFixedTensorCoordinateBundle BiranII.OriginalFirstFixedEtaleQuotientChart
open BiranII.OriginalSurfaceAffineLabel BiranII.ActualLocalEtaleChartBaseChange

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "Hi" i:arg z:arg => (HomogeneousLocalization.Away (grade (Jb i))
  (reesAlgebra.monomialDegreeOne z))
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

theorem actual_original_second_native_crossing_chart_near_strict_surface
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) (pivot : Fin 2) :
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
      let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Uabs : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
      let Istr := (((Uabs.ι ≫ pullback.fst Pu z₀).ker).comap c).comap fCut
      let J₀ : F.IdealSheafData := (Jcenter t r M E).comap fCut
      let off₀ : F.Opens := ⟨(J₀.support : Set ↥F)ᶜ, J₀.support.isClosed.isOpen_compl⟩
      let P := MvPolynomial (Option (Fin 2)) k
      let Fc : P →+* Polynomial (A i) := originalFirstPrebaseCoordinateCoeff coord
      let x : P := MvPolynomial.X (some pivot)
      let Kc : Ideal P := Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))
      let hx : x ∈ Kc := Ideal.subset_span ⟨some pivot, Set.mem_univ _, rfl⟩
      let he : Kc.map Fc = Jb i := actual_original_first_prebase_local_center_is_coordinate_extension
        (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
      let hX : Fc x ∈ Jb i := he ▸ Ideal.mem_map_of_mem Fc hx
      let H := Hi i hX
      let coeff : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
      let sub : P →+* P := (TauCeti.coordinateBlowupSubst (R := k)
        (Set.univ : Set (Option (Fin 2))) (some pivot)).toRingHom
      let d : FixedTensorCoordinateChart Fc coeff sub := originalFirstPrebaseActualAxisChartBundle
        (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer hEtale pivot
      let I₀ : Ideal P := Ideal.span ({x * MvPolynomial.X none} : Set P)
      let Jτ : Ideal H := Ideal.span ({coeff Polynomial.X} : Set H)
      let cut : FixedEtaleQuotientChart d.η I₀ Jτ := originalFirstPrebaseActualCrossingBundle
        (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer hEtale pivot
      let κ : k →+* P ⧸ I₀ := (Ideal.Quotient.mk I₀).comp MvPolynomial.C
      let bnd := originalFirstPrebaseActualCrossingInOriginalFibre
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i coord hKer hEtale pivot
      let Q : Scheme.{u} := Spec (CommRingCat.of (P ⧸ I₀))
      let β : Spec (CommRingCat.of (H ⧸ Jτ)) ⟶ pullback Pu z₀ := bnd.inclusion
      let η : Spec (CommRingCat.of (H ⧸ Jτ)) ⟶ Q := Spec.map (CommRingCat.ofHom cut.θ)
      let pQ : Q ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom κ)
      ∃ a : F ⟶ pullback Pu z₀,
        IsPullback a fBase (pullback.snd Pu z₀) (Spec.map g) ∧
        ∃ e : pullback a β ⟶ pullback pQ (Spec.map g),
          IsPullback (pullback.snd a β) e η (pullback.fst pQ (Spec.map g)) ∧
          let o : pullback a β ⟶ F := pullback.fst a β
          let Woff := o ⁻¹ᵁ off₀
          ∃ l : Woff.toScheme ⟶ L.obj,
            IsOpenImmersion l ∧ Etale (Woff.ι ≫ e) ∧
            l ≫ L.toFirstZero = Woff.ι ≫ o ∧
            ∀ x : ↥(pullback a β), o x ∈ Set.range Istr.subschemeι → x ∈ Woff := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC g sZero F fBase fCut
    L c Uabs Istr J₀ off₀ P Fc x Kc hx he hX H coeff sub d I₀ Jτ cut κ bnd Q β η pQ
  obtain ⟨a,HA,_ha,e,hOpen,hEtale,HE,_he⟩ :=
    actual_original_first_crossing_chart_on_physical_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i coord hKer hEtale pivot t E
  let _ : IsOpenImmersion (pullback.fst a β) := hOpen
  let _ : Etale e := hEtale
  let _ : IsIso (L.toFirstZero ∣_ off₀) :=
    actual_original_second_rees_physical_cut_isIso_off_cut_center
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
  obtain ⟨jS,hjS⟩ : ∃ jS : Istr.subscheme ⟶ off₀.toScheme, jS ≫ off₀.ι = Istr.subschemeι :=
    actual_original_first_strict_surface_factors_off_second_cut_center
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E
  let o : pullback a β ⟶ F := pullback.fst a β
  obtain ⟨l,hl,he,hb⟩ := actual_open_chart_lifts_over_off_center_iso
    L.toFirstZero off₀ o e
  refine ⟨a,HA,e,HE,l,hl,he,hb,?_⟩
  intro z hz
  change o z ∈ (off₀ : Set ↥F)
  rw [← Scheme.Opens.range_ι]
  obtain ⟨y,hy⟩ := hz
  exact ⟨jS y, (Scheme.Hom.comp_apply jS off₀.ι y).symm.trans
    ((congrArg (fun g : Istr.subscheme ⟶ F => g y) hjS).trans hy)⟩

end
end BiranII.OriginalSecondPhysicalOffCenterCrossingChart
