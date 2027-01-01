import EPIPaperIActualTwistedSpecialNodeBranches
import Mathlib.RingTheory.MvPowerSeries.Expand

/-! Coarse monomial readback in the actual completed regular chart.
The two coarse coordinates are the native images x^m,w^m, and the
remaining prefix is the actual smoothing parameter (xw)^k. -/
namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
open Finsupp
variable {K : Type*} [Field K]

private theorem nodeIndex_all (i : Fin 2) : nodeIndex i = 1 := by
  fin_cases i <;> simp [nodeIndex]

theorem parameter_pow_monomial (k : ℕ) :
    (parameter K)^k = MvPowerSeries.monomial (k • nodeIndex) (1 : K) := by
  rw [parameter_monomial, MvPowerSeries.monomial_pow, one_pow]

def coarsePiece (m : ℕ) (hm : m ≠ 0) (k : ℕ) (f : CompletedChart K) :
    CompletedChart K :=
  (parameter K)^k * MvPowerSeries.expand m hm f

theorem coarse_piece_read (m : ℕ) (hm : m ≠ 0) (k : ℕ)
    (f : CompletedChart K) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff (k • nodeIndex + m • e) (coarsePiece m hm k f) =
      MvPowerSeries.coeff e f := by
  rw [coarsePiece, parameter_pow_monomial, MvPowerSeries.coeff_add_monomial_mul,
    one_mul, MvPowerSeries.coeff_expand_smul]

theorem coarse_piece_wrong_residue (m : ℕ) (hm : m ≠ 0)
    {k : ℕ} (hk : k < m) (f : CompletedChart K) (d : Fin 2 →₀ ℕ)
    (i : Fin 2) (hi : d i % m ≠ k) :
    MvPowerSeries.coeff d (coarsePiece m hm k f) = 0 := by
  classical
  rw [coarsePiece, parameter_pow_monomial, MvPowerSeries.coeff_monomial_mul]
  by_cases hd : k • nodeIndex ≤ d
  · rw [ite_eq_left hd, one_mul]
    apply MvPowerSeries.coeff_expand_of_not_dvd (i:=i)
    intro hdiv
    obtain ⟨t,ht⟩ := hdiv
    have hki : k ≤ d i := by
      have e := Finsupp.le_def.mp hd i
      simpa only [Finsupp.nsmul_apply, nodeIndex_all, nsmul_eq_mul, Nat.cast_id, mul_one] using e
    have he : d i - k = m*t := by
      simpa only [Finsupp.tsub_apply, Finsupp.nsmul_apply, nodeIndex_all,
        nsmul_eq_mul, Nat.cast_id, mul_one] using ht
    have hq : d i = k + m*t := (Nat.add_sub_of_le hki).symm.trans
      (congrArg (fun n => k+n) he)
    exact hi (by rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk])
  · rw [ite_eq_right hd]

/-- Actual exponent table after discarding the literal common parameter prefix. -/
def coarseIndex (m : ℕ) (d : Fin 2 →₀ ℕ) :=
  d.mapRange (fun n => n/m) (Nat.zero_div m)

theorem coarseIndex_apply (m : ℕ) (d : Fin 2 →₀ ℕ) (i : Fin 2) :
    coarseIndex m d i = d i / m := rfl

theorem coarse_index_decomposition (m k : ℕ) (d : Fin 2 →₀ ℕ)
    (hk : ∀ i, d i % m = k) :
    d = k • nodeIndex + m • coarseIndex m d := by
  apply Finsupp.ext
  intro i
  have e := Nat.mod_add_div (d i) m
  rw [hk i] at e
  simpa only [Finsupp.add_apply, Finsupp.nsmul_apply, nodeIndex_all,
    nsmul_eq_mul, Nat.cast_id, mul_one, coarseIndex_apply] using e.symm

theorem coarse_piece_read_residue (m : ℕ) (hm : m ≠ 0) (k : ℕ)
    (f : CompletedChart K) (d : Fin 2 →₀ ℕ)
    (hk : ∀ i, d i % m = k) :
    MvPowerSeries.coeff d (coarsePiece m hm k f) =
      MvPowerSeries.coeff (coarseIndex m d) f := by
  exact (congrArg (fun e : Fin 2 →₀ ℕ =>
    MvPowerSeries.coeff e (coarsePiece m hm k f))
      (coarse_index_decomposition m k d hk)).trans
        (coarse_piece_read m hm k f (coarseIndex m d))

end
end EPI.Incidence.Coble.TwistedNode
