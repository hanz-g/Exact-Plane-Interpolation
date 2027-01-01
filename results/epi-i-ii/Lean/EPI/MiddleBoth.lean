import EPI.MiddleValues
import EPI.MiddleBridge

/-! The same three finite-end factors and the same fourth pole bounds give both maximal-rank results, in every characteristic-zero field. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

open EPI.Moment.Line Polynomial

variable {r : Row} {i j : ℕ} {K : Type*} [Field K] [CharZero K] {b : Fin 3 → K}

theorem increasing (u : Ready r) (k : Fin 3) (i j : ℕ) (v : i ≤ j) (w : j < r.a) :
    poles r k i ≤ poles r k j := by
  obtain ⟨p,_,_,q,f⟩ := values u u.radius_pos le_rfl
  obtain ⟨a,c,d,_⟩ := f i (v.trans_lt w)
  obtain ⟨a',c',d',_⟩ := f j w
  have e : (r.j i:ℝ) ≤ r.j j := by exact_mod_cast (show r.j i ≤ r.j j by unfold Row.j; omega)
  have x := mul_le_mul_of_nonneg_left e p.le
  have y := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr q.le)
  fin_cases k
  · change poles r 0 i ≤ poles r 0 j
    rw [← a.floor,← a'.floor]
    exact Int.floor_mono (by linarith only [x])
  · change poles r 1 i ≤ poles r 1 j
    rw [← c.floor,← c'.floor]
    exact Int.floor_mono (by linarith only [x])
  · change poles r 2 i ≤ poles r 2 j
    rw [← d.floor,← d'.floor]
    exact Int.floor_mono (by linarith only [y])

def jets (r : Row) (b : Fin 3 → K) (e : ℤ) :=
  taylorJets r.a e (total (poles r)) (right r) (clear r.a (poles r) b) r.lengths

theorem both (u : Ready r) (v : ∀ i, b i ≠ 0) :
    Function.Injective (jets r b r.deg) ∧ Function.Surjective (jets r b (r.deg+1)) :=
  all_ends v (increasing u) r.nested (decrease u) (joint u)

theorem kernel (u : Ready r) (v : ∀ i, b i ≠ 0) :
    (Module.finrank K (LinearMap.ker (jets r b (r.deg+1))):ℤ) =
      r.a+balance r.a (right r) (level r.a r.deg (total (poles r)) r.lengths) := by
  rw [jets,(clear_chain v (increasing u)).gap_formula r.nested (decrease u) (joint u),
    sum_gaps,sub_neg_eq_add]

end One

end
end EPI.Tail.Middle
