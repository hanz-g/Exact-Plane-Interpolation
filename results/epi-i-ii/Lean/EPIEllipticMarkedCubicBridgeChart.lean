import EPIEllipticMarkedCubicTwoContacts

/-! A semilocal chart of the two contacts gives the order of the discriminant. Distinct tangent lines suffice, with no choice of their ordering. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R]

structure BridgeChart (W : WeierstrassCurve (PowerSeries K)) (R : Type*) [CommRing R] where
  φ : PowerSeries K →+* R
  u : R
  t : R
  prime : Prime u
  reduced : ¬ u ∣ t
  base : φ X = u*t
  x : R
  y : R
  eqn : (W.map φ).toAffine.Equation (u*x) (u*y)
  f : R →+* K
  g : R →+* K
  bridge : f u = 0 ∧ g u = 0
  old : f t = 0 ∧ g t = 0
  distinct : f x * g y ≠ g x * f y

variable {W}
theorem BridgeChart.order (c : BridgeChart W R) (h : AtNode W) : OrderTwo W.Δ := by
  have k (a : R) (z : R) (v : c.u ∣ a+c.t*z) : c.f a = 0 ∧ c.g a = 0 := by
    obtain ⟨w,m⟩ := v
    constructor
    · simpa only [map_add,map_mul,c.old.1,c.bridge.1,zero_mul,add_zero] using congrArg c.f m
    · simpa only [map_add,map_mul,c.old.2,c.bridge.2,zero_mul,add_zero] using congrArg c.g m
  apply order_two_of_contacts W c.φ c.prime c.reduced c.base c.x c.y c.eqn h
  · intro z j
    obtain ⟨a,b⟩ := k _ _ j
    exact c.distinct (by rw [a,b,mul_zero,mul_zero])
  · intro z j
    obtain ⟨a,b⟩ := k _ _ j
    apply c.distinct
    rw [map_add] at a b
    linear_combination c.f c.x * b - c.g c.x * a

end
end EPI.Elliptic.MarkedCubic
