import BiranIIOriginalFirstPrebaseExceptionalThreeChartCover
import BiranIIOriginalFirstPrebaseStrictSurfaceOnTau
import BiranIIOriginalFirstPrebaseActualCrossingInOriginalFibre

/-! Every point of the actual original strict/exceptional seam belongs to
one of the two native axis-pivot crossing chart opens, since the actual
tau-pivot chart does not meet the original strict transform. -/
namespace EPI.ActualOriginalFirstSeamAxisPoint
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
local notation "tauι" i:arg h:arg => (Proj.awayι (Gri i) (reesAlgebra.monomialDegreeOne h)
  (reesAlgebra.monomialDegreeOne_mem_grade h) (by decide : 0 < (1 : ℕ)))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))


open BiranII.OriginalFirstPrebaseExceptionalFibre

open BiranII.OriginalSurfaceAffineLabel

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)


open BiranII.OriginalFirstPrebaseExceptionalOwnMarkedRees
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter
open BiranII.OriginalFirstPrebaseMarkedThreeOpenCover BiranII.OriginalFirstPrebaseThreeChartCover
open BiranII.OriginalFirstPrebaseNativeExceptionalFullIdeal
open BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

open BiranII.OriginalFirstPrebaseStrictSurfaceOnTau
open BiranII.OriginalFirstPrebaseActualCrossingInOriginalFibre

open BiranII.OriginalFirstPrebaseStrictSurfaceImage
local notation "strictI" => (originalFirstPrebaseStrictSurfaceImageIdeal
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))
local notation "bnd" i:arg coord:arg hKer:arg hEta:arg pivot:arg =>
  (originalFirstPrebaseActualCrossingInOriginalFibre
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord hKer hEta pivot)

private theorem strict_unit_on_parameter_pivot
    (hProper : IsProper Pu) (i : ι) (y : Polynomial (A i)) (hy : y = Polynomial.X)
    (h : y ∈ Jb i) : (strictI).comap (std i h) = ⊤ := by
  subst y
  exact actual_original_first_prebase_strict_surface_ideal_is_unit_on_tau
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper i

theorem actual_original_first_seam_axis_point
    (hProper : IsProper Pu) (i : ι)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEta : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord))))
    (z : ↥(pullback uY (p i))) (hz : (emb i) z ∈ ((strictI).support : Set ↥Zb)) :
    ∃ pivot : Fin 2, pullback.fst uY (p i) z ∈
      Set.range (bnd i coord hKer hEta pivot).inclusion := by
  let F := originalFirstPrebaseCoordinateCoeff coord
  let s : Option (Fin 2) → Polynomial (A i) := fun j => F (MvPolynomial.X j)
  let hS : Ideal.span (Set.range s) = Jb i := actual_original_first_prebase_three_generators
    (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
    (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
  let hs (j : Option (Fin 2)) : s j ∈ Jb i := hS ▸ Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨l, hl⟩ := actual_original_first_prebase_exceptional_factors_own_marked_rees
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  let cov := originalFirstPrebaseMarkedThreeOpenCover
    (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
    (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
  obtain ⟨j, y, hy⟩ := cov.exists_eq (l z)
  let b := tauι i (hs j)
  have hb : b y = l z := hy
  have hStd : std i (hs j) y = (emb i) z :=
    (Scheme.Hom.comp_apply b (leg i) y).trans
      ((congrArg (leg i) hb).trans ((Scheme.Hom.comp_apply l (leg i) z).symm.trans
        (congrArg (fun g : pullback uY (p i) ⟶ Zb => g z) hl)))
  cases j with
  | none =>
      have ht : (strictI).comap (std i (hs none)) = ⊤ :=
        strict_unit_on_parameter_pivot (π := π) (A := A) (v := v) (hv := hv) (I := I)
          (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
          hProper i (s none) (actual_original_first_prebase_coordinate_parameter coord) (hs none)
      have hMem : y ∈ ((strictI).comap (std i (hs none))).support := by
        rw [Scheme.IdealSheafData.support_comap]
        change std i (hs none) y ∈ (strictI).support
        exact hStd.symm ▸ hz
      rw [ht, Scheme.IdealSheafData.support_top] at hMem
      exact False.elim hMem
  | some pivot =>
      let d := bnd i coord hKer hEta pivot
      have hCross := d.over_native
      have hv' : std i (hs (some pivot)) y = m₀ (pullback.fst uY (p i) z) :=
        hStd.trans (Scheme.Hom.comp_apply (pullback.fst uY (p i)) m₀ z)
      obtain ⟨r, _, hr⟩ := Scheme.exists_preimage_of_isPullback hCross y
        (pullback.fst uY (p i) z) hv'
      exact ⟨pivot, r, hr⟩

end
end EPI.ActualOriginalFirstSeamAxisPoint
