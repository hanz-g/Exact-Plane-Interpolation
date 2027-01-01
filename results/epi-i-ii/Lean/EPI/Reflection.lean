import EPI.RuledInjection

/-! Interchanging the original and the opposite contacts negates
the odd part and exchanges the substitution with its adjugate. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a : Contact → K} {H P : ℕ}

theorem Regular.neg (reg : Regular a) : Regular (-a) where
  nonzero e := neg_ne_zero.mpr (reg.nonzero e)
  separated := by simpa only [Pi.neg_apply,neg_sq] using reg.separated

theorem negative_product (a : Contact → K) : product (-a) = reflected a := by
  rw [reflected_eq]
  rfl

theorem reflected_negative (a : Contact → K) : reflected (-a) = product a := by
  rw [← negative_product,neg_neg]

theorem negative_delta (a : Contact → K) : delta (-a) = delta a := by
  simp only [delta,Pi.neg_apply,neg_sq]

variable [CharZero K]

theorem negative_even (a : Contact → K) : evenPart (-a) = evenPart a := by
  apply comp_sq_inj
  dsimp only
  have p := split_sq (-a)
  have n := split_neg (-a)
  rw [negative_product,split_neg] at p
  rw [reflected_negative,split_sq] at n
  apply mul_left_cancel₀ (by norm_num : (2 : K[X]) ≠ 0)
  linear_combination -p - n

theorem negative_odd (a : Contact → K) : oddPart (-a) = -oddPart a := by
  apply comp_sq_inj
  dsimp only
  have p := split_sq (-a)
  rw [negative_product,split_neg,negative_even] at p
  rw [neg_comp]
  apply mul_left_cancel₀ X_ne_zero
  linear_combination -p

theorem reflected_pair {S : Type*} [CommRing S] (a : Contact → K) (f : K[X] →+* S)
    (x y : S) : r₀ (-a) f x y = s₀ a f x y ∧ r₁ (-a) f x y = s₁ a f x y := by
  rw [r₀,r₁,s₀,s₁,negative_even,negative_odd,map_neg]
  constructor <;> ring

theorem reflected_sub (a : Contact → K) (w : Col H P → K) :
    backward (-a) w = forward a w := by
  rw [backward,forward,(reflected_pair a _ _ _).1,(reflected_pair a _ _ _).2]

theorem reflected_forward (a : Contact → K) (w : Col H P → K) :
    forward (-a) w = backward a w := by
  rw [← reflected_sub,neg_neg]

omit [CharZero K] in
theorem weighted_old (a : Contact → K) (w : Col H P → K) (U : ℕ)
    (h : Weighted a w U) : OldOrder (-a) w U := by
  intro e j
  apply dvd_trans _ (h j)
  rw [reflected_power,Cubic.divisor]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ e)

end
end EPI.Roster.Transform
