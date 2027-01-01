import EPIPaperIMovingDefect

/-! For any prescribed system its rank in the moving quotient is at least its ordinary jet rank minus the defect of the binary test. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}

namespace Motion
variable (F : Motion K W H J k) (p : V →ₗ[K] H)

variable [FiniteDimensional K W]

theorem defect : ∀ᶠ t in cofinite, finrank K (ker (F.proj t)) ≤ finrank K (ker F.bottom) := by
  filter_upwards [F.moving_bound (0 : W →ₗ[K] H)] with t ht
  rw [LinearMap.comp_zero,LinearMap.comp_zero,LinearMap.ker_zero,LinearMap.ker_zero] at ht
  exact Nat.le_of_add_le_add_right ht

theorem quotient [FiniteDimensional K V] : ∀ᶠ t in cofinite,
    finrank K (range (F.low.comp p)) + finrank K (ker (F.proj t)) ≤
      finrank K (range ((range (F.proj t)).mkQ.comp p)) + finrank K (ker F.bottom) := by
  filter_upwards [F.moving_bound p] with t ht
  have a := (F.low.comp p).finrank_range_add_finrank_ker
  have b := ((range (F.proj t)).mkQ.comp p).finrank_range_add_finrank_ker
  omega

theorem position (U : Submodule K H) [FiniteDimensional K U] :
    ∀ᶠ t in cofinite,
      finrank K (U.map F.low) + finrank K (ker (F.proj t)) ≤
        finrank K (U.map (range (F.proj t)).mkQ) + finrank K (ker F.bottom) := by
  filter_upwards [F.quotient U.subtype] with t ht
  rw [LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype] at ht
  exact ht

theorem injective (i : Function.Injective F.bottom) :
    ∀ᶠ t in cofinite, Function.Injective (F.proj t) := by
  filter_upwards [F.defect] with t ht
  rw [ker_eq_bot.mpr i,finrank_bot] at ht
  exact ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ht))

theorem rank_test (i : Function.Injective F.bottom) (U : Submodule K H)
    [FiniteDimensional K U] (h : min (finrank K U) e ≤ finrank K (U.map F.low)) :
    ∀ᶠ t in cofinite, Function.Injective (F.proj t) ∧
      min (finrank K U) e ≤ finrank K (U.map (range (F.proj t)).mkQ) := by
  filter_upwards [F.injective i,F.position U] with t ht r
  rw [ker_eq_bot.mpr i,finrank_bot,add_zero] at r
  exact ⟨ht,h.trans ((Nat.le_add_right _ _).trans r)⟩

end Motion

end
end EPI.MovingZero
