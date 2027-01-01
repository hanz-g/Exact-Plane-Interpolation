import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Fin

/-! The literal action x ↦ ξ x, w ↦ ξ⁻¹ w on the original completed
regular chart. Its eigenspace condition is expressed with the actual
coefficients, not with an abstract chosen grading. -/
namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
open Finsupp

variable {K : Type*} [Field K]

def cyclicScalars (ξ : K) : Fin 2 → K :=
  fun i => if i = 0 then ξ else ξ⁻¹

def cyclicAction (ξ : K) :
    MvPowerSeries (Fin 2) K →+* MvPowerSeries (Fin 2) K :=
  MvPowerSeries.rescale (cyclicScalars ξ)

theorem cyclicAction_coeff (ξ : K) (f : MvPowerSeries (Fin 2) K)
    (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (cyclicAction ξ f) =
      (ξ ^ d 0 * (ξ⁻¹) ^ d 1) * MvPowerSeries.coeff d f := by
  rw [cyclicAction, MvPowerSeries.coeff_rescale,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [cyclicScalars]

private theorem character_weight_iff {ξ : K} {m r a b : ℕ}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) :
    ξ ^ a * (ξ⁻¹) ^ b = ξ ^ r ↔ a % m = (b+r) % m := by
  have hz := pow_ne_zero b (h.ne_zero hm)
  have e : (ξ ^ a * (ξ⁻¹) ^ b) * ξ ^ b = ξ ^ a := by
    rw [mul_assoc, inv_pow, inv_mul_cancel₀ hz, mul_one]
  constructor
  · intro h'
    have eq' := congrArg (fun t : K => t * ξ ^ b) h'
    rw [e, ← pow_add, add_comm r b] at eq'
    have cc := (h.isOfFinOrder hm).pow_inj_mod.mp eq'
    simpa only [← h.eq_orderOf] using cc
  · intro eq'
    have e' : ξ ^ a = ξ ^ (b+r) := (h.isOfFinOrder hm).pow_inj_mod.mpr
      (by simpa only [← h.eq_orderOf] using eq')
    apply mul_right_cancel₀ hz
    rw [e, ← pow_add, add_comm r b, e']

/-- Native support criterion for every character of the literal cyclic action. -/
theorem cyclic_character_coefficients {ξ : K} {m r : ℕ}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)
    (f : MvPowerSeries (Fin 2) K) :
    cyclicAction ξ f = ξ ^ r • f ↔
      ∀ d : Fin 2 →₀ ℕ, d 0 % m ≠ (d 1 + r) % m →
        MvPowerSeries.coeff d f = 0 := by
  constructor
  · intro e d hd
    have c := congrArg (fun q : MvPowerSeries (Fin 2) K =>
      MvPowerSeries.coeff d q) e
    rw [cyclicAction_coeff, map_smul, smul_eq_mul] at c
    by_contra! hn
    exact hd ((character_weight_iff h hm).mp (mul_right_cancel₀ hn c))
  · intro e
    apply MvPowerSeries.ext
    intro d
    rw [cyclicAction_coeff, map_smul, smul_eq_mul]
    by_cases hd : d 0 % m = (d 1 + r) % m
    · rw [(character_weight_iff h hm).mpr hd]
    · rw [e d hd, mul_zero, mul_zero]

/-- Literal coefficient-character projector, with no new chart algebra. -/
def characterProject (m r : ℕ) :
    MvPowerSeries (Fin 2) K → MvPowerSeries (Fin 2) K :=
  fun f d => if d 0 % m = (d 1+r) % m then MvPowerSeries.coeff d f else 0

theorem characterProject_coeff (m r : ℕ) (f : MvPowerSeries (Fin 2) K)
    (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (characterProject m r f) =
      if d 0 % m = (d 1+r) % m then MvPowerSeries.coeff d f else 0 := rfl

theorem characterProject_eigen {ξ : K} {m r : ℕ}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (f : MvPowerSeries (Fin 2) K) :
    cyclicAction ξ (characterProject m r f) = ξ ^ r • characterProject m r f := by
  apply (cyclic_character_coefficients h hm _).mpr
  intro d hd
  rw [characterProject_coeff, ite_eq_right hd]

theorem characterProject_fixes {ξ : K} {m r : ℕ}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (f : MvPowerSeries (Fin 2) K)
    (hf : cyclicAction ξ f = ξ ^ r • f) :
    characterProject m r f = f := by
  have c := (cyclic_character_coefficients h hm f).mp hf
  apply MvPowerSeries.ext
  intro d
  rw [characterProject_coeff]
  by_cases hd : d 0 % m = (d 1+r) % m
  · rw [ite_eq_left hd]
  · rw [ite_eq_right hd, c d hd]

theorem cyclic_invariant_coefficients {ξ : K} {m : ℕ}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (f : MvPowerSeries (Fin 2) K) :
    cyclicAction ξ f = f ↔
      ∀ d : Fin 2 →₀ ℕ, d 0 % m ≠ d 1 % m → MvPowerSeries.coeff d f = 0 := by
  simpa only [pow_zero, one_smul, add_zero] using
    (cyclic_character_coefficients (r:=0) h hm f)

end
end EPI.Incidence.Coble.TwistedNode
