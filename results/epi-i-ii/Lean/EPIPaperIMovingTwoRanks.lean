import EPIPaperIMovingSymbolRank

/-! Two ranks suffice. The pole test needs only the upper bound, even for exact equality in the conclusion. -/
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


open PowerSeries

namespace Frame
variable (R : Frame K W H a)

open scoped Polynomial
variable {p : ker (R.π 0) →ₗ[K] K[X]} {y : K}
  [FiniteDimensional K W]

theorem loss (d : e+k=a) (g : R.SymbolAt p y k) (b : ordinaryAt (range p) y)
    (U : Submodule K H) [FiniteDimensional K U] : ∀ᶠ t in cofinite,
    finrank K (U.map (R.jets e)) + finrank K (ker (R.π t)) ≤
      finrank K (U.map (range (R.π t)).mkQ) +
        (finrank K (ker p) + (finrank K (range p) - k)) := by
  rw [← R.initial_dimension d g b]
  exact (R.motion d).position U

theorem no_loss (d : e+k=a) (g : R.SymbolAt p y k) (b : ordinaryAt (range p) y)
    (z : Function.Injective p) (v : finrank K (ker (R.π 0)) ≤ k) :
    Function.Injective (R.motion d).bottom := by
  rw [← ker_eq_bot,← Submodule.finrank_eq_zero,R.initial_dimension d g b,
    ker_eq_bot.mpr z,finrank_bot,finrank_range_of_inj z,Nat.sub_eq_zero_of_le v,zero_add]

theorem two_ranks (d : e+k=a) (g : R.SymbolAt p y k) (b : ordinaryAt (range p) y)
    (z : Function.Injective p) (v : finrank K (ker (R.π 0)) ≤ k)
    (U : Submodule K H) [FiniteDimensional K U]
    (r : min (finrank K U) e ≤ finrank K (U.map (R.jets e))) :
    ∀ᶠ t in cofinite, Function.Injective (R.π t) ∧
      min (finrank K U) e ≤ finrank K (U.map (range (R.π t)).mkQ) :=
  (R.motion d).rank_test (R.no_loss d g b z v) U r

theorem exact_two_ranks [FiniteDimensional K H] (d : e+k=a)
    (g : R.SymbolAt p y k) (b : ordinaryAt (range p) y)
    (z : Function.Injective p) (v : finrank K (ker (R.π 0)) ≤ k)
    (U : Submodule K H) (r : min (finrank K U) e ≤ finrank K (U.map (R.jets e)))
    (u : e ≤ finrank K (range (R.jets e))) (l : finrank K H ≤ finrank K W + e) :
    ∀ᶠ t in cofinite, Function.Injective (R.π t) ∧
      finrank K H = finrank K (range (R.π t)) + e ∧
      finrank K (U ⊓ range (R.π t) : Submodule K H) = finrank K U - e :=
  (R.motion d).sharp (R.no_loss d g b z v) U r u l

end Frame

end
end EPI.MovingZero
