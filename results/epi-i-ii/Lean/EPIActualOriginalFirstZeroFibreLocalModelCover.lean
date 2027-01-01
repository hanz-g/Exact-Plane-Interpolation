import EPIActualOriginalFirstTauZeroChartSmooth
import EPIActualOriginalFirstOffZeroChartSmooth
import EPIActualOriginalSecondSelectedSeamCrossingCover
import EPIActualOriginalFirstTotalSmooth
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The glued open cover and its three marked pivots give each point of the first absolute zero fibre a smooth two-dimensional chart or an étale coordinate crossing chart. -/
namespace EPI.ActualOriginalFirstZeroFibreLocalModelCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))
local notation "tauι" i:arg h:arg => (Proj.awayι (Gri i) (reesAlgebra.monomialDegreeOne h)
  (reesAlgebra.monomialDegreeOne_mem_grade h) (by decide : 0 < (1 : ℕ)))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram
open BiranII.OriginalFirstPrebaseMarkedThreeOpenCover

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))
local notation "Cb" => (originalFirstGlueCover (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (owns := owns))
local notation "Db" => (originalFirstGlueCoverDirected (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns) (avoid := avoid))
local notation "Gb" => (originalFirstRelativeGluingData (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns) (avoid := avoid))



open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseThreeChartCover
open BiranII.OriginalFirstPrebaseActualCrossingBundle BiranII.OriginalFirstPrebaseActualCrossingInOriginalFibre
open EPI.ActualOriginalFirstTauZeroChartSmooth EPI.ActualOriginalFirstOffZeroChartSmooth
open EPI.ActualOriginalSecondSelectedSeamCrossingCover
local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "offtag" V:arg h:arg => (FirstCenterTag.off (U := Ub) (W := Wb) V h)
local notation "offLeg" V:arg h:arg => (originalFirstGluedChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  (offtag V h))

/-- A point lies in an actual smooth-surface chart or an actual étale
chart to the same original coordinate two-factor node reference model. -/
def NativeCentralLocalChartAt (k : Type u) [Field k] {X : Scheme.{u}}
    (pX : X ⟶ Spec (CommRingCat.of k)) (z : ↥X) : Prop :=
  (∃ (H : Scheme.{u}) (j : H ⟶ X), IsOpenImmersion j ∧
    SmoothOfRelativeDimension 2 (j ≫ pX) ∧ z ∈ Set.range j) ∨
  (∃ (pivot : Fin 2) (H : Scheme.{u}) (j : H ⟶ X)
    (e : H ⟶ Spec (CommRingCat.of (NativeSelectedNodeRing k pivot))),
    IsOpenImmersion j ∧ Etale e ∧
    e ≫ nativeSelectedNodeGround k pivot = j ≫ pX ∧ z ∈ Set.range j)

private theorem native_tau_pivot_local_chart_at
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEta : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord))))
    (x : Polynomial (A i)) (hx : x ∈ Jb i) (hxTau : x = Polynomial.X)
    (y : ↥(Spec (CommRingCat.of (Hi i hx)))) (z : ↥(pullback Pu z₀))
    (h : std i hx y = m₀ z) :
    NativeCentralLocalChartAt k (pullback.snd Pu z₀) z := by
  subst x
  obtain ⟨l, Hl, hOpen, hSmooth⟩ := actual_original_first_tau_zero_chart_smooth
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord hKer hEta
  obtain ⟨w, _, hw⟩ := Scheme.exists_preimage_of_isPullback Hl y z h
  exact Or.inl ⟨_, l, hOpen, hSmooth, w, hw⟩

theorem actual_original_first_zero_fibre_local_model_cover
    (hY : SmoothOfRelativeDimension 2 π)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEta : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i))))) :
    ∀ z : ↥(pullback Pu z₀), NativeCentralLocalChartAt k (pullback.snd Pu z₀) z := by
  intro z
  let _ : (Cb).LocallyDirected := Db
  let d : (Cb).RelativeGluingData := Gb
  obtain ⟨a, y, hy⟩ := d.cover.exists_eq (m₀ z)
  change (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) a) y = m₀ z at hy
  rcases a with ⟨i | O⟩
  · let F := originalFirstPrebaseCoordinateCoeff (coord i)
    let s : Option (Fin 2) → Polynomial (A i) := fun j => F (MvPolynomial.X j)
    let hS : Ideal.span (Set.range s) = Jb i := actual_original_first_prebase_three_generators
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) (coord i) (hKer i)
    let hs (j : Option (Fin 2)) : s j ∈ Jb i := hS ▸ Ideal.subset_span ⟨j, rfl⟩
    let yP : ↥(Proj (Gri i)) := y
    let jMarked : Proj (Gri i) ⟶ Zb := leg i
    have hyP : jMarked yP = m₀ z := hy
    let cov := originalFirstPrebaseMarkedThreeOpenCover
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) (coord i) (hKer i)
    obtain ⟨j, w, hw⟩ := cov.exists_eq yP
    let b := tauι i (hs j)
    have hb : b w = yP := hw
    have hStd : (std i (hs j)) w = m₀ z :=
      (Scheme.Hom.comp_apply b jMarked w).trans ((congrArg jMarked hb).trans hyP)
    cases j with
    | none =>
        exact native_tau_pivot_local_chart_at (π := π) (A := A) (v := v) (hv := hv) (I := I)
          (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
          i (coord i) (hKer i) (hEta i) (s none) (hs none)
          (actual_original_first_prebase_coordinate_parameter (coord i)) w z hStd
    | some pivot =>
        let dNode := originalFirstPrebaseActualCrossingInOriginalFibre
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i (coord i) (hKer i) (hEta i) pivot
        let cut := originalFirstPrebaseActualCrossingBundle
          (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
          (hI := hI) (avoid := avoid i) (hp := owns i) (coord i) (hKer i) (hEta i) pivot
        obtain ⟨q, _, hq⟩ := Scheme.exists_preimage_of_isPullback dNode.over_native w z hStd
        exact Or.inr ⟨pivot, _, dNode.inclusion, Spec.map (CommRingCat.ofHom cut.θ),
          dNode.isOpen, cut.étale, dNode.over_ground.symm, q, hq⟩
  · let yO : ↥O.val.toScheme := y
    let jOff : O.val.toScheme ⟶ Zb := offLeg (O.val) (O.property)
    have hyO : jOff yO = m₀ z := hy
    obtain ⟨e, hOpen, _hβ, _hg, hSmooth⟩ :=
      actual_original_first_off_zero_chart_smooth
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) hY O.val O.property
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback m₀ (offLeg O.val O.property)) z yO hyO.symm
    obtain ⟨r, hr⟩ := e.hom.homeomorph.surjective w
    exact Or.inl ⟨_, e.hom ≫ pullback.fst m₀ (offLeg O.val O.property),
      hOpen, hSmooth, r, (Scheme.Hom.comp_apply _ _ _).trans
        ((congrArg (pullback.fst m₀ (offLeg O.val O.property)) hr).trans hw)⟩

end
end EPI.ActualOriginalFirstZeroFibreLocalModelCover
