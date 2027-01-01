import EPIPaperIMovingTwoRanks

/-! Use as many divided rows as the actual binary rank. The fixed kernel cancels against the invisible pole sections. -/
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

theorem cancel (U : Submodule K H) [FiniteDimensional K U]
    (d : e + finrank K (range p) = a) (g : R.SymbolAt p y (finrank K (range p)))
    (b : ordinaryAt (range p) y) :
    ∀ᶠ t in cofinite, finrank K (ker p) ≤ finrank K (ker (R.π t)) →
      finrank K (ker (R.π t)) = finrank K (ker p) ∧
      finrank K (U.map (R.jets e)) ≤ finrank K (U.map (range (R.π t)).mkQ) := by
  filter_upwards [R.loss d g b U,(R.motion d).defect] with t h ht
  rw [R.initial_dimension d g b,Nat.sub_self,add_zero] at ht
  rw [Nat.sub_self,add_zero] at h
  intro keep
  have z : finrank K (ker (R.π t)) = finrank K (ker p) := le_antisymm ht keep
  exact ⟨z,by omega⟩

theorem recover {U : Submodule K H} [FiniteDimensional K U]
    (d : e + finrank K (range p) = a) (g : R.SymbolAt p y (finrank K (range p)))
    (b : ordinaryAt (range p) y) (r : min (finrank K U) e ≤ finrank K (U.map (R.jets e))) :
    ∀ᶠ t in cofinite, finrank K (ker p) ≤ finrank K (ker (R.π t)) →
      finrank K (ker (R.π t)) = finrank K (ker p) ∧
      min (finrank K U) e ≤ finrank K (U.map (range (R.π t)).mkQ) ∧
      finrank K (U ⊓ range (R.π t) : Submodule K H) ≤ finrank K U - e := by
  filter_upwards [R.cancel U d g b] with t h
  intro ht
  have v := r.trans (h ht).2
  have m := Motion.quotient_dimension U (range (R.π t))
  exact ⟨(h ht).1,v,by omega⟩

end Frame

end
end EPI.MovingZero
