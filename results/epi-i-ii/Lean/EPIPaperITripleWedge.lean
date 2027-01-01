import EPIPaperIPencilCount
import Mathlib.RingTheory.PowerSeries.Order

/-! Five exceptions suffice in any chart of the pencil. Multiplicity three follows from equality of directions on the whole nonreduced neighbourhood. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]

open PowerSeries

theorem fixed_direction {a b c d r : PowerSeries K} {m : ℕ}
    (l : PowerSeries.X ^ m ∣ b-r*a) (u : PowerSeries.X ^ m ∣ d-r*c) :
    PowerSeries.X ^ m ∣ a*d-b*c := by
  have h := (u.mul_left a).sub (l.mul_right c)
  convert h using 1
  ring

theorem five_of_direction {E : X → V →ₗ[K] Plane K} {v w : V} {P : X}
    {a b c d r : PowerSeries K} (S : Finset X) (m : X → ℕ)
    (support : ∀ x, x ∈ S ↔ 0 < m x) (budget : ∑ x ∈ S, m x ≤ 7)
    (localOrder : (m P : ENat) = (a*d-b*c).order)
    (l : PowerSeries.X ^ 3 ∣ b-r*a) (u : PowerSeries.X ^ 3 ∣ d-r*c)
    (base : ∀ x, E x v ≠ 0 ∨ E x w ≠ 0)
    (zeros : ∀ x, wedge (E x v) (E x w) = 0 → x ∈ S) :
    ∃ B : Finset K, B.card ≤ 5 ∧ ∀ t ∉ B, Nowhere E (v+t • w) := by
  have q : 3 ≤ m P := by
    have o := nat_le_order_iff.mpr (X_pow_dvd_iff.mp (fixed_direction l u))
    rw [← localOrder] at o
    exact_mod_cast o
  exact five S m ((support P).mpr (by omega)) (fun x => (support x).mp) budget q base zeros

end
end EPI.MovingZero
