import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Abel

/-! Finite generation over K[[X]] from finite generation modulo X
and X-adic separation. Completeness of the module is not assumed. -/
noncomputable section
open scoped BigOperators

namespace EPI.PowerSeriesSeparatedNakayama
universe u v w
variable {K : Type u} [CommRing K] {M : Type v} [AddCommGroup M] [Module (PowerSeries K) M]
variable {ι : Type w} [Fintype ι]

private theorem rem_step (l : ι → M) (c : ι → K) (p q : ι → PowerSeries K)
    (z z' : M) (hz : z = (∑ i, PowerSeries.C (c i) • l i) + (PowerSeries.X : PowerSeries K) • z')
    (hp : ∀ i, p i = (PowerSeries.X : PowerSeries K) * q i + PowerSeries.C (c i)) :
    z - (∑ i, p i • l i) = (PowerSeries.X : PowerSeries K) • (z' - ∑ i, q i • l i) := by
  have h : (∑ i, p i • l i) = (PowerSeries.X : PowerSeries K) • (∑ i, q i • l i) + ∑ i, PowerSeries.C (c i) • l i := by
    simp_rw [hp,add_smul,mul_smul]
    rw [Finset.sum_add_distrib,Finset.smul_sum]
  rw [hz,h,smul_sub]
  abel

private theorem series_tail (a : ℕ → K) (n : ℕ) :
    PowerSeries.mk (fun k => a (n+k)) =
      (PowerSeries.X : PowerSeries K) * PowerSeries.mk (fun k => a ((n+1)+k)) + PowerSeries.C (a n) := by
  let s := PowerSeries.mk (fun k => a (n+k))
  have h : PowerSeries.mk (fun k => PowerSeries.coeff (k+1) s) =
      PowerSeries.mk (fun k => a ((n+1)+k)) := by
    ext j
    simp only [s,PowerSeries.coeff_mk]
    exact congrArg a (by omega)
  have hC : PowerSeries.constantCoeff s = a n := by
    simp only [s,PowerSeries.constantCoeff_mk,add_zero]
  exact (PowerSeries.eq_X_mul_shift_add_const s).trans
    (congrArg₂ (fun b c => (PowerSeries.X : PowerSeries K)*b + PowerSeries.C c) h hC)

/-- Every vector is one literal power-series combination of the chosen
lifts. The residual errors telescope as X^n multiples; no module limit is taken. -/
theorem exists_powerSeries_coefficients (l : ι → M)
    (hLift : ∀ z : M, ∃ (c : ι → K) (y : M), z = (∑ i, PowerSeries.C (c i) • l i) + (PowerSeries.X : PowerSeries K) • y)
    (hSep : ∀ z : M, (∀ n : ℕ, ∃ y : M, (PowerSeries.X : PowerSeries K)^n • y = z) → z = 0)
    (z : M) : ∃ a : ι → PowerSeries K, z = ∑ i, a i • l i := by
  classical
  choose c next hn using hLift
  let y : ℕ → M := Nat.rec z (fun _ w => next w)
  let a (n : ℕ) (i : ι) := PowerSeries.mk (fun k => c (y (n+k)) i)
  let d (n : ℕ) := y n - ∑ i, a n i • l i
  have hStep (n : ℕ) : d n = (PowerSeries.X : PowerSeries K) • d (n+1) :=
    rem_step l (c (y n)) (a n) (a (n+1)) (y n) (y (n+1))
      (hn (y n)) (fun i => series_tail (fun k => c (y k) i) n)
  have hPow (n : ℕ) : d 0 = (PowerSeries.X : PowerSeries K)^n • d n := by
    induction n with
    | zero => rw [pow_zero,one_smul]
    | succ n ih =>
      exact ih.trans ((congrArg (fun w : M => (PowerSeries.X : PowerSeries K)^n • w) (hStep n)).trans
        (by rw [pow_succ,mul_smul]))
  have hd : d 0 = 0 := hSep _ (fun n => ⟨d n,(hPow n).symm⟩)
  exact ⟨a 0,sub_eq_zero.mp hd⟩

theorem finite_of_finitely_generated_mod_X_of_separated (l : ι → M)
    (hLift : ∀ z : M, ∃ (c : ι → K) (y : M), z = (∑ i, PowerSeries.C (c i) • l i) + (PowerSeries.X : PowerSeries K) • y)
    (hSep : ∀ z : M, (∀ n : ℕ, ∃ y : M, (PowerSeries.X : PowerSeries K)^n • y = z) → z = 0) :
    Module.Finite (PowerSeries K) M := by
  classical
  have h : Submodule.span (PowerSeries K) (Set.range l) = (⊤ : Submodule (PowerSeries K) M) := by
    apply top_unique
    intro z _
    obtain ⟨a,rfl⟩ := exists_powerSeries_coefficients l hLift hSep z
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))
  exact ⟨h ▸ Submodule.fg_span (Set.finite_range l)⟩

end EPI.PowerSeriesSeparatedNakayama
