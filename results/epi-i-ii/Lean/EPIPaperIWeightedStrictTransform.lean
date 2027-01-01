import EPIPaperIExceptionalCancellation
import Mathlib.RingTheory.Ideal.Maps

/-! Pull the weighted ideal to a chart and remove the actual
exceptional factor. The chart equation may change by the leading
translation along the base. Neither the ring map nor the
exceptional factor is required to be invertible. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t d g : A} {p q w u a b : ℕ} {ρ : A →+* B}

variable {R : Type*} [CommRing R] {X Y T F : R}

theorem map_weight (φ : R →+* A) (e : φ T = t)
    (h : F ∈ initialWeightIdeal X T q w) : φ F ∈ initialWeightIdeal (φ X) t q w := by
  have l : initialWeightIdeal X T q w ≤ Ideal.comap φ (initialWeightIdeal (φ X) t q w) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,k,h,rfl⟩
    change φ (X^i*T^k) ∈ initialWeightIdeal (φ X) t q w
    rw [map_mul,map_pow,map_pow,e]
    exact monomial_mem_initialWeightIdeal _ _ _ _ _ _ h
  exact l h

variable [IsDomain A] [IsDomain B]

theorem Parameter.transform (P : Parameter ρ t) (φ : R →+* A) (e : φ T = t)
    {c z : A} (eq : φ X = c*x + t^q*z) (f : φ F = d*g)
    (hx : ρ x ≠ 0) (reg : ∀ r, ρ x ∣ ρ d*r → ρ x ∣ r)
    (hq : 0 < q) (h : F ∈ initialWeightIdeal X T q w) :
    g ∈ initialWeightIdeal x t q w := by
  apply P.cancel_aux hx reg hq
  rw [← f]
  exact initialWeightIdeal_le_of_coordinate_change q w eq (map_weight φ e h)

theorem Parameter.transform_joint [DecompositionMonoid B] (P : Parameter ρ t)
    (φ : R →+* A) (e : φ T = t)
    {c z c' z' : A} (eqx : φ X = c*x + t^q*z) (eqy : φ Y = c'*y + t^p*z')
    (f : φ F = d*g) (hx : ρ x ≠ 0) (hy : ρ y ≠ 0)
    (pair : IsRelPrime (ρ x) (ρ y))
    (fx : IsRelPrime (ρ x) (ρ d)) (fy : IsRelPrime (ρ y) (ρ d))
    (hq : 0 < q) (hp : 0 < p) (h : F ∈ joint X Y T q p w u) :
    g ∈ joint x y t q p w u := by
  rw [P.joint_eq hx hy pair hq hp]
  have l := joint_le _ _ _ _ _ _ _ h
  exact ⟨P.transform φ e eqx f hx (fun _ => fx.dvd_of_dvd_mul_left) hq l.1,
    P.transform φ e eqy f hy (fun _ => fy.dvd_of_dvd_mul_left) hp l.2⟩

end
end EPI.Incidence.Coble.TwoWeights
