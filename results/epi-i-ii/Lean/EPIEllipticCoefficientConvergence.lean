import EPIEllipticCoefficientBasis
import Mathlib.RingTheory.PowerSeries.PiTopology

/-! Convergence in the coefficientwise topology. Finite support in each degree replaces analytic tail estimates. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

open scoped PowerSeries.WithPiTopology
variable {S : Type*} [Field S] {f : PowerSeries K →+* S} {P R T : Sˣ}
variable {c : ℤ → ℤ → S}

theorem series_sum [TopologicalSpace K] (b : Balanced n h l) (m : 0 < n)
    (N v : ℤ) (d j k : ℕ) (L : (PowerSeries K)ˣ) (ξ : PowerSeries K) :
    HasSum (term n h N l v d j k L ξ) (series n h N l v d j k L ξ) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro t
  have z := coefficient_finite b m N v d j k t L ξ
  change (Function.support (fun y => coeff t (term n h N l v d j k L ξ y))).Finite at z
  rw [series,coeff_mk,finsum_eq_sum_of_support_subset _ (s:=z.toFinset)
    (by simp only [Set.Finite.coe_toFinset,Set.Subset.rfl])]
  apply hasSum_sum_of_ne_finset_zero
  intro y a
  simpa only [Set.Finite.mem_toFinset,Function.mem_support,not_not] using a

theorem series_mapped [TopologicalSpace K] [TopologicalSpace S]
    (b : Balanced n h l) (m : 0 < n) (hf : Continuous f)
    (N v : ℤ) (d j k : ℕ) (L : (PowerSeries K)ˣ) (ξ : PowerSeries K) :
    HasSum (fun y => f (term n h N l v d j k L ξ y)) (f (series n h N l v d j k L ξ)) :=
  (series_sum b m N v d j k L ξ).map f hf

end
end EPI.Elliptic
