import EPI.RotationFinite
import EPI.MiddleSharp

/-! One and the same assertion for all critical pairs from order 8184 onwards, with the exact two gap multiplicities. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Tail EPI.Moment.Line

theorem solo {d m : ℕ} (s : Strip d m) (p : 8184 ≤ m) (h : m < 200000) : Solo d m := by
  rcases lt_or_ge m 60000 with v|v
  · exact Finite.accepted (Middle.One.assigned d m p v s)
  obtain ⟨u,_,w⟩ := short s (by exact_mod_cast v) (by exact_mod_cast h)
  exact ⟨u,w⟩

theorem strip {d m : ℕ} (s : Strip d m) (p : 8184 ≤ m) : Solo d m ∨ Double d m := by
  rcases lt_or_ge m 200000 with v|v
  · exact Or.inl (solo s p v)
  obtain ⟨u,w,_,_,h⟩ := long s (by exact_mod_cast v)
  exact Or.inr ⟨u,w,h⟩

namespace Model

variable {d m : ℤ} (u : Model d m)

def gap (i : Fin u.a) :=
  Moment.ordered u.a (Line.level u.a (Tail.e d m) (total u.P) u.q) i - u.R i

theorem bit (i : Fin u.a) : u.gap i = 0 ∨ u.gap i = 1 := by
  have h := u.ordered i
  rw [u.decreasing.ordered] at h
  change u.R i ≤ _ ∧ _ ≤ u.R i+1 at h
  unfold gap q
  omega

theorem unit_sum : ∑ i : Fin u.a, u.gap i = u.δ := by
  have h := sum_gaps u.a u.R (Line.level u.a (Tail.e d m) (total u.P) (lengths u.b u.z))
  simp_rw [u.decreasing.ordered] at h
  rw [u.value,neg_neg] at h
  exact h

theorem unit_card : (#{i : Fin u.a | u.gap i = 1}:ℤ) = u.δ := by
  rw [← u.unit_sum,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases u.bit i with h|h <;> simp [h]

theorem zero_card : (#{i : Fin u.a | u.gap i = 0}:ℤ) = u.a-u.δ := by
  have x : #{i : Fin u.a | u.gap i = 0} + #{i : Fin u.a | u.gap i = 1} = u.a := by
    have v (i : Fin u.a) : (u.gap i = 1) ↔ ¬u.gap i = 0 := by have := u.bit i; omega
    simp only [v,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  have := u.unit_card
  omega

theorem kernel_card {K : Type*} [Field K] [CharZero K] {x : Fin 3 → K}
    (v : ∀ i, x i ≠ 0) :
    Module.finrank K (LinearMap.ker (u.jets x (Tail.e d m+1))) = #{i : Fin u.a | u.gap i = 0} :=
  Int.ofNat_injective ((u.rank v).2.2.trans u.zero_card.symm)

end Model

end
end EPI.Moment.Rotation
