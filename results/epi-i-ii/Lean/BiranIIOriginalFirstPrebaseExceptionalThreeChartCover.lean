import BiranIIOriginalFirstPrebaseExceptionalOwnMarkedRees
import BiranIIOriginalFirstPrebaseNativeExceptionalFullIdeal
import BiranIIOriginalFirstPrebaseExceptionalFibreNativeOpen
import BiranIIOriginalFirstPrebaseMarkedThreeOpenCover
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Genuine entire E_i cover indexed by the actual x, y, τ directions.
Every source is the exact quotient by J_i in the same native arm. -/
namespace BiranII.OriginalFirstPrebaseExceptionalThreeChartCover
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

theorem actual_original_first_prebase_exceptional_three_chart_cover
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) :
    let F := originalFirstPrebaseCoordinateCoeff coord
    let s : Option (Fin 2) → Polynomial (A i) := fun j => F (MvPolynomial.X j)
    let hS : Ideal.span (Set.range s) = Jb i := actual_original_first_prebase_three_generators
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hs (j : Option (Fin 2)) : s j ∈ Jb i := hS ▸ Ideal.subset_span ⟨j, rfl⟩
    let H (j : Option (Fin 2)) := Hi i (hs j)
    let Iex (j : Option (Fin 2)) := Ideal.map (algebraMap (Polynomial (A i)) (H j)) (Jb i)
    let Q (j : Option (Fin 2)) := Spec (CommRingCat.of (H j ⧸ Iex j))
    let q (j : Option (Fin 2)) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Iex j)))
    ∃ e : ∀ j, Q j ⟶ pullback uY (p i),
      (∀ j, IsPullback (q j) (e j) (std i (hs j)) (emb i) ∧ IsOpenImmersion (e j)) ∧
      (∀ z : ↥(pullback uY (p i)), ∃ (j : Option (Fin 2)) (u : ↥(Q j)), e j u = z) := by
  intro F s hS hs H Iex Q q
  classical
  let E := pullback uY (p i)
  let eX : E ⟶ Zb := emb i
  have hEach (j : Option (Fin 2)) : ∃ e : Q j ⟶ E,
      IsPullback (q j) e (std i (hs j)) eX ∧ IsOpenImmersion e := by
    obtain ⟨κ, Hκ⟩ := actual_original_first_prebase_native_exceptional_full_ideal
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i (hs j)
    obtain ⟨e, He, _, hO⟩ := actual_original_first_prebase_exceptional_fibre_native_open
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i (hs j) (q j) (Spec.map (CommRingCat.ofHom κ)) Hκ
    exact ⟨e, He, hO⟩
  choose e hE using hEach
  refine ⟨e, hE, ?_⟩
  obtain ⟨l, hl⟩ := actual_original_first_prebase_exceptional_factors_own_marked_rees
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  let cov := originalFirstPrebaseMarkedThreeOpenCover
    (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
    (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
  intro z
  obtain ⟨j, y, hy⟩ := cov.exists_eq (l z)
  let b := tauι i (hs j)
  have hb : b y = l z := hy
  have hz : (std i (hs j)) y = eX z :=
    (Scheme.Hom.comp_apply b (leg i) y).trans
      ((congrArg (leg i) hb).trans ((Scheme.Hom.comp_apply l (leg i) z).symm.trans
        (congrArg (fun (g : E ⟶ Zb) => g z) hl)))
  obtain ⟨t, _, ht⟩ := Scheme.exists_preimage_of_isPullback (hE j).1 y z hz
  exact ⟨j, t, ht⟩

end
end BiranII.OriginalFirstPrebaseExceptionalThreeChartCover
