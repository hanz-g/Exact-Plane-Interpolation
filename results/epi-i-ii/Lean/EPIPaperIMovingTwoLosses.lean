import EPIPaperIMovingLinked

/-! For the first branch pay only the kernel of pole evaluation. For the second pay only the dimension of the whole pole system minus the fast power. -/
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
variable {S : Type*} [AddCommGroup S] [Module K S]
    [FiniteDimensional K V] (f : V →ₗ[K] H) (g : V →ₗ[K] S) (B : Submodule K S)
    [FiniteDimensional K B]

theorem linked (d : e + finrank K (range p) = a)
    (sym : R.SymbolAt p y (finrank K (range p))) (b : ordinaryAt (range p) y)
    (r : min (finrank K (survives f g B)) e ≤
      finrank K ((survives f g B).map (R.jets e))) :
    ∀ᶠ t in cofinite,
      (finrank K (matching f g B (range (R.π t))) : ℤ) + finrank K (ker (R.π t)) ≤
      max ((finrank K (ker f) : ℤ) + finrank K (ker p))
        ((finrank K (ker g) : ℤ) + finrank K B + finrank K (ker (R.π 0)) - a) := by
  filter_upwards [R.loss d sym b (survives f g B)] with t h
  rw [Nat.sub_self,add_zero] at h
  have h' := (Nat.add_le_add_right r _).trans h
  have w := linked_loss f g B (range (R.π t)) h'
  have q := p.finrank_range_add_finrank_ker
  omega

end Frame

end
end EPI.MovingZero
