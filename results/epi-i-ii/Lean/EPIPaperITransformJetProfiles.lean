import EPIPaperIJetFlagQuotients

/-! On the strict transform, division by an exceptional factor preserves
the entire system of filtered jets when it is regular on the curve
and its zero set on the curve misses the crossing. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t d g : A} {p q w u a b : ℕ} {ρ : A →+* B}

variable [IsDomain A] [IsDomain B]

theorem Parameter.cancel_profile (P : Parameter ρ t) (hx : ρ x ≠ 0) (hq : 0 < q)
    (reg : ∀ r, ρ x ∣ ρ d*r → ρ x ∣ r)
    (miss : IsCoprime (Ideal.Quotient.mk (baseCurve x t) y)
      (Ideal.Quotient.mk (baseCurve x t) d))
    (h : d*g ∈ allowed x y t q p a b w) : g ∈ allowed x y t q p a b w := by
  have hg := P.cancel_aux hx reg hq (allowed_le _ _ _ _ _ _ _ _ h)
  apply (P.allowed_iff hx hq hg).mpr
  intro i
  have l := (P.allowed_iff hx hq (Ideal.mul_mem_left _ d hg)).mp h i
  change _ ∣ P.coordinates hx w hq (d • classOf hg) i at l
  rw [map_smul,Pi.smul_apply] at l
  exact miss.pow_left.dvd_of_dvd_mul_left l

variable {R : Type*} [CommRing R] {X Y T F : R}

theorem Parameter.transform_profile [DecompositionMonoid B] (P : Parameter ρ t)
    (φ : R →+* A) (e : φ T = t)
    {c z c' z' : A} (eqx : φ X = c*x + t^q*z) (eqy : φ Y = c'*y + t^p*z')
    (f : φ F = d*g) (hx : ρ x ≠ 0) (hy : ρ y ≠ 0)
    (pair : IsRelPrime (ρ x) (ρ y))
    (reg : ∀ r, ρ x ∣ ρ d*r → ρ x ∣ r)
    (miss : IsCoprime (Ideal.Quotient.mk (baseCurve x t) y)
      (Ideal.Quotient.mk (baseCurve x t) d))
    (hq : 0 < q) (hp : 0 < p) (hw : w ≤ q*a)
    (h : F ∈ allowed X Y T q p a b w) : g ∈ allowed x y t q p a b w := by
  apply P.cancel_profile hx hq reg miss
  rw [← f,allowed_eq x y t hq hp hw]
  rw [allowed_eq X Y T hq hp hw] at h
  obtain ⟨r,l,s,m,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  refine Submodule.mem_sup.mpr ⟨φ r,?_,φ s,?_,rfl⟩
  · exact initialWeightIdeal_le_of_coordinate_change _ _ eqx (map_weight φ e l)
  · rw [P.joint_eq hx hy pair hq hp]
    have i := joint_le _ _ _ _ _ _ _ m
    exact ⟨initialWeightIdeal_le_of_coordinate_change _ _ eqx (map_weight φ e i.1),
      initialWeightIdeal_le_of_coordinate_change _ _ eqy (map_weight φ e i.2)⟩

end
end EPI.Incidence.Coble.TwoWeights
