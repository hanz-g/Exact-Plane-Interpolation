import EPI.MomentTwoSided

/-! The upper test is exactly reverse dominance for the original section map. Negation reverses inequalities at the complementary integer level 1-p. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

variable {lo hi mid a i l j k : ℕ} {R T : ℕ → ℤ} {p : ℤ}

theorem reflected (R : ℕ → ℤ) (a : ℕ) (p : ℤ) :
    above (fun i => R (a-1-i)) 0 a p = above R 0 a p := by
  rw [above,above,← range_eq_Ico,card_filter,card_filter]
  exact sum_range_reflect (fun i => if p ≤ R i then 1 else 0) a

theorem complementary (R : ℕ → ℤ) (a : ℕ) (p : ℤ) :
    above R 0 a p + above (fun i => -R i) 0 a (1-p) = a := by
  have t : ∀ i, 1-p ≤ -R i ↔ ¬p ≤ R i := fun i => by omega
  unfold above
  rw [← range_eq_Ico]
  simp only [t]
  rw [card_filter_add_card_filter_not,card_range]

theorem above_congr {f g : ℕ → ℤ} (h : ∀ i, i < a → f i = g i) :
    above f 0 a p = above g 0 a p := by
  unfold above
  rw [← range_eq_Ico]
  exact congrArg card (filter_congr fun i b => by rw [h i (mem_range.mp b)])

theorem reversed_dominance {B : ℕ → ℤ} (e : ∀ i, i < a → T i = -B (a-1-i)) :
    Dominates a T R ↔ Dominates a (fun i => -R i) B := by
  have t (q : ℤ) : above T 0 a q + above B 0 a (1-q) = a := by
    rw [above_congr e,reflected (fun j => -B j),add_comm]
    have w := complementary B a (1-q)
    rwa [show 1-(1-q)=q by omega] at w
  constructor
  · intro u p
    have y := t (1-p)
    have z := complementary R a (1-p)
    rw [show 1-(1-p)=p by omega] at y z
    have := u (1-p)
    omega
  · intro u p
    have y := t p
    have z := complementary R a p
    have := u (1-p)
    omega

theorem euler (a : ℕ) (e : ℤ) (L R q : ℕ → ℤ) :
    balance a R (capacity (a-1) e L q) =
      (∑ i ∈ range a, (e+1+L i+R i)) - ∑ i ∈ range a, q i := by
  rw [balance,Fin.sum_univ_eq_sum_range (fun j => R j-capacity (a-1) e L q j)]
  simp only [capacity,sum_sub_distrib,sum_add_distrib,sum_range_reflect]
  ring

end
end EPI.Moment
