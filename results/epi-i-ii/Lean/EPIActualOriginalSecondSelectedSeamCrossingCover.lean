import EPIActualOriginalFirstSeamAxisPoint
import EPIActualOffChartLiftRange
import BiranIIOriginalSecondPhysicalOffCenterCrossingChart
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Every point of the actual selected old/vertical attaching seam has
an open neighborhood etale over the literal two-axis node model over the
same original field. The selected residue and all marking arrows are
unchanged, and the native physical chart is retained in the construction. -/
namespace EPI.ActualOriginalSecondSelectedSeamCrossingCover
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
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))


open BiranII.OriginalFirstPhysicalCrossingChart BiranII.OriginalFirstPrebaseActualCrossingInOriginalFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter
open BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalFirstPrebaseActualAxisChartBundle BiranII.OriginalFirstPrebaseActualCrossingBundle
open BiranII.OriginalFirstFixedTensorCoordinateBundle BiranII.OriginalFirstFixedEtaleQuotientChart
open BiranII.OriginalSurfaceAffineLabel BiranII.ActualLocalEtaleChartBaseChange

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalSecondCenterAvoidsStrictSurface
open EPI.ActualOriginalFirstSeamAxisPoint EPI.ActualOffChartLiftRange

local notation "Zb" => (BiranII.OriginalFirstCenterRelativeGlued.originalFirstGluedRees
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "strictI" => (originalFirstPrebaseStrictSurfaceImageIdeal
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

/-- The unextended original coordinate crossing model. -/
abbrev NativeSelectedNodeRing (k : Type u) [Field k] (pivot : Fin 2) : Type u :=
  MvPolynomial (Option (Fin 2)) k ⧸
    Ideal.span ({MvPolynomial.X (some pivot) * MvPolynomial.X none} :
      Set (MvPolynomial (Option (Fin 2)) k))

def nativeSelectedNodeGround (k : Type u) [Field k] (pivot : Fin 2) :
    Spec (CommRingCat.of (NativeSelectedNodeRing k pivot)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk
    (Ideal.span ({MvPolynomial.X (some pivot) * MvPolynomial.X none} :
      Set (MvPolynomial (Option (Fin 2)) k)))).comp
      (MvPolynomial.C : k →+* MvPolynomial (Option (Fin 2)) k)))

/-- Full pointwise selected seam claim, with the same actual ideals and
ground map. Naming this avoids carrying the existential node type across
the long original dependent gluing telescope. -/
def NativeSelectedSeamChartClaim (k : Type u) [Field k] {X : Scheme.{u}}
    (pX : X ⟶ Spec (CommRingCat.of k)) (I J : X.IdealSheafData) : Prop :=
  ∀ z : ↥X, z ∈ (I.support : Set ↥X) → z ∈ (J.support : Set ↥X) →
    ∃ (pivot : Fin 2) (H : Scheme.{u}) (j : H ⟶ X)
      (e : H ⟶ Spec (CommRingCat.of (NativeSelectedNodeRing k pivot))),
      IsOpenImmersion j ∧ Etale e ∧
      e ≫ nativeSelectedNodeGround k pivot = j ≫ pX ∧ z ∈ Set.range j

theorem native_selected_seam_chart_claim_iff (k : Type u) [Field k] {X : Scheme.{u}}
    (pX : X ⟶ Spec (CommRingCat.of k)) (I J : X.IdealSheafData) :
    NativeSelectedSeamChartClaim k pX I J ↔
      (∀ z : ↥X, z ∈ (I.support : Set ↥X) → z ∈ (J.support : Set ↥X) →
        ∃ pivot : Fin 2,
          ∃ (H : Scheme.{u}) (j : H ⟶ X)
            (e : H ⟶ Spec (CommRingCat.of
              (MvPolynomial (Option (Fin 2)) k ⧸
                Ideal.span ({MvPolynomial.X (some pivot) * MvPolynomial.X none} :
                  Set (MvPolynomial (Option (Fin 2)) k))))),
            IsOpenImmersion j ∧ Etale e ∧
            e ≫ Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk
              (Ideal.span ({MvPolynomial.X (some pivot) * MvPolynomial.X none} :
                Set (MvPolynomial (Option (Fin 2)) k)))).comp
                (MvPolynomial.C : k →+* MvPolynomial (Option (Fin 2)) k))) =
              j ≫ pX ∧ z ∈ Set.range j) :=
  Iff.rfl

theorem actual_original_second_selected_seam_crossing_cover
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hProper : IsProper Pu) (i : ι)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEta : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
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
      let c : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Jv : X'.IdealSheafData := (emb i).ker.comap c
      ∀ (α : K ⟶ CommRingCat.of k),
        g ≫ α = 𝟙 (CommRingCat.of k) →
        Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r) →
        let fZ := L.toFirstZero ≫ fBase
        let Zk : Scheme.{u} := pullback fZ (Spec.map α)
        let a := pullback.fst fZ (Spec.map α)
        let Isel : Zk.IdealSheafData :=
          (((strictI).comap (fCut ≫ c)).comap L.toFirstZero).comap a
        let Jsel : Zk.IdealSheafData := ((Jv.comap G.toFirst).comap L.toTotal).comap a
        NativeSelectedSeamChartClaim k (pullback.snd fZ (Spec.map α)) Isel Jsel := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC g sZero F fBase fCut L
    c Jv α hα _hResidue fZ Zk a Isel Jsel
  unfold NativeSelectedSeamChartClaim
  intro z hzOld hzVert
  let zPhys : ↥F := L.toFirstZero (a z)
  have hOldF : zPhys ∈ ((strictI).comap (fCut ≫ c)).support := by
    change z ∈ ((((strictI).comap (fCut ≫ c)).comap L.toFirstZero).comap a).support at hzOld
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] at hzOld
    exact hzOld
  have hOldA : (fCut ≫ c) zPhys ∈ (strictI).support := by
    have h := hOldF
    rw [Scheme.IdealSheafData.support_comap] at h
    exact h
  have hVertical : c (G.toFirst (L.toTotal (a z))) ∈ (emb i).ker.support := by
    change z ∈ (((((emb i).ker.comap c).comap G.toFirst).comap L.toTotal).comap a).support at hzVert
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
      Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] at hzVert
    exact hzVert
  have hCartPt : G.toFirst (L.toTotal (a z)) = fCut zPhys :=
    (Scheme.Hom.comp_apply L.toTotal G.toFirst (a z)).symm.trans
      ((congrArg (fun f : L.obj ⟶ X' => f (a z)) L.cartesian.w).trans
        (Scheme.Hom.comp_apply L.toFirstZero fCut (a z)))
  have hV : (fCut ≫ c) zPhys ∈ (emb i).ker.support := by
    change c (fCut zPhys) ∈ (emb i).ker.support
    rw [← hCartPt]
    exact hVertical
  let _ : IsClosedImmersion m₀ :=
    actual_original_first_prebase_absolute_cut_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  let _ : IsClosedImmersion (pullback.fst uY (p i)) :=
    actual_original_first_prebase_exceptional_fibre_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i
  let _ : IsClosedImmersion (emb i) := inferInstance
  have hSupp : ((emb i).ker.support : Set ↥Zb) = Set.range (emb i) := by
    rw [Scheme.Hom.support_ker]
    exact (emb i).isClosedEmbedding.isClosed_range.closure_eq
  have hV' : (fCut ≫ c) zPhys ∈ ((emb i).ker.support : Set ↥Zb) := hV
  have hRangeE : (fCut ≫ c) zPhys ∈ Set.range (emb i) :=
    (congrArg (fun S : Set ↥Zb => (fCut ≫ c) zPhys ∈ S) hSupp).mp hV'
  obtain ⟨x,hx⟩ := hRangeE
  have hxOld : (emb i) x ∈ (strictI).support := hx.symm ▸ hOldA
  obtain ⟨pivot,hPivot⟩ := actual_original_first_seam_axis_point
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper i coord hKer hEta x hxOld
  let d := originalFirstPrebaseActualCrossingInOriginalFibre
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord hKer hEta pivot
  let P := MvPolynomial (Option (Fin 2)) k
  let I₀ : Ideal P := Ideal.span ({MvPolynomial.X (some pivot) * MvPolynomial.X none} : Set P)
  let κ : k →+* P ⧸ I₀ := (Ideal.Quotient.mk I₀).comp MvPolynomial.C
  let bQ := Spec.map (CommRingCat.ofHom κ)
  obtain ⟨aF,_HA,haF,e,hOpen,hEt,_HE,he⟩ :=
    actual_original_first_crossing_chart_on_physical_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i coord hKer hEta pivot t E
  have hFirstComp : aF ≫ m₀ = fCut ≫ c := haF.trans (Category.assoc _ _ _)
  have hFirstPoint : aF zPhys = pullback.fst uY (p i) x :=
    (Scheme.Hom.isClosedEmbedding m₀).injective
      ((Scheme.Hom.comp_apply aF m₀ zPhys).symm.trans
        ((congrArg (fun f : F ⟶ Zb => f zPhys) hFirstComp).trans
          (hx.symm.trans (Scheme.Hom.comp_apply (pullback.fst uY (p i)) m₀ x))))
  let o := pullback.fst aF d.inclusion
  have hRange : zPhys ∈ Set.range o := by
    change zPhys ∈ Set.range (pullback.fst aF d.inclusion)
    rw [Scheme.Pullback.range_fst]
    change aF zPhys ∈ Set.range d.inclusion
    exact hFirstPoint.symm ▸ hPivot
  let J₀ : F.IdealSheafData := (Jcenter t r M E).comap fCut
  let off₀ : F.Opens := ⟨(J₀.support : Set ↥F)ᶜ, J₀.support.isClosed.isOpen_compl⟩
  have hDisj : Disjoint (((strictI).comap c).support : Set ↥X')
      ((Jcenter t r M E).support : Set ↥X') :=
    actual_original_second_center_support_disjoint_first_strict_surface
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E
  have hOldX : fCut zPhys ∈ ((strictI).comap c).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hOldA
  have hOff : zPhys ∈ off₀ := by
    change zPhys ∉ ((Jcenter t r M E).comap fCut).support
    rw [Scheme.IdealSheafData.support_comap]
    exact fun hc => (Set.disjoint_left.mp hDisj) hOldX hc
  let _ : IsOpenImmersion o := hOpen
  let _ : Etale e := hEt
  let _ : IsIso (L.toFirstZero ∣_ off₀) :=
    actual_original_second_rees_physical_cut_isIso_off_cut_center
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
  have hAg : Spec.map α ≫ Spec.map g = 𝟙 (Spec (CommRingCat.of k)) :=
    (Spec.map_comp g α).symm.trans ((congrArg Spec.map hα).trans (Spec.map_id _))
  obtain ⟨l,_hl,_hbl,n,hO,hN,hGround,hPoint⟩ :=
    actual_selected_residue_off_crossing_chart_at_point L.toFirstZero fBase off₀ o
      bQ (Spec.map g) e (Spec.map α) he hAg z ⟨hRange,hOff⟩
  let j := pullback.fst (pullback.fst fZ (Spec.map α)) l
  exact ⟨pivot, _, j, n, hO, hN, hGround, hPoint⟩

end
end EPI.ActualOriginalSecondSelectedSeamCrossingCover
