import EPIEllipticMarkedCubicTranslateBridge

/-! Both ends are read before any choice of Weierstrass coordinates. The leading unit rescales both tangent vectors and preserves their independence. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R]
variable (δ : Fin 6 → PowerSeries K) (l : IsUnit (δ 5))

structure RawContacts (δ : Fin 6 → PowerSeries K) (R : Type*) [CommRing R] where
  φ : PowerSeries K →+* R
  u : R
  t : R
  prime : Prime u
  reduced : ¬ u ∣ t
  base : φ X = u*t
  x : R
  y : R
  r : PowerSeries K
  s : PowerSeries K
  eqn : raw (φ ∘ δ) 1 (u*x+φ r) (u*y+φ s) = 0
  f : R →+* K
  g : R →+* K
  bridge : f u = 0 ∧ g u = 0
  old : f t = 0 ∧ g t = 0
  first_base : ∀ z, f (φ z) = constantCoeff z
  last_base : ∀ z, g (φ z) = constantCoeff z
  distinct : f x * g y ≠ g x * f y

variable {δ} (b : RawContacts δ R)

def RawContacts.shift := toOrigin (δ 5*b.r) (δ 5*b.s)

def RawContacts.centered (l : IsUnit (δ 5)) : Contacts (b.shift • curve δ) R where
  φ := b.φ
  u := b.u
  t := b.t
  prime := b.prime
  reduced := b.reduced
  base := b.base
  x := b.φ (δ 5)*b.x
  y := b.φ (δ 5)*b.y
  eqn := by
    rw [mul_left_comm b.u (b.φ _),mul_left_comm b.u (b.φ _)]
    exact center_chart δ b.φ b.r b.s _ _ b.eqn
  f := b.f
  g := b.g
  bridge := b.bridge
  old := b.old
  first_base := b.first_base
  last_base := b.last_base
  distinct := by
    simp only [map_mul,b.first_base,b.last_base]
    have h := (l.map constantCoeff).ne_zero
    intro e
    apply mul_ne_zero (pow_ne_zero 2 h) (sub_ne_zero.mpr b.distinct)
    linear_combination e

omit [IsDomain R] in
theorem RawContacts.slopes (l : IsUnit (δ 5)) :
    (b.centered l).slope₀ = b.f b.y / b.f b.x ∧
    (b.centered l).slope₁ = b.g b.y / b.g b.x := by
  have h := (l.map constantCoeff).ne_zero
  simp only [Contacts.slope₀,Contacts.slope₁,centered,map_mul,b.first_base,b.last_base,
    mul_div_mul_left _ _ h,and_self]

end
end EPI.Elliptic.MarkedCubic
