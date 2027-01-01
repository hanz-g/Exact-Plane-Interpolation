import BiranIIReesClosedIdealGamma

/-! Take powers before mapping to the genuine ideal sheaf. Separate from the local regular
principal equations. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u v
variable {X : Scheme.{u}} {A : Type v} [CommRing A]
  (a : A →+* Γ(X, ⊤)) (I : Ideal A)

theorem schemeExtendedIdeal_pow (n : ℕ) :
    schemeExtendedIdeal a (I ^ n) = (schemeExtendedIdeal a I) ^ n := by
  apply Scheme.IdealSheafData.ext
  funext U
  let b : Γ(X, ⊤) →+* Γ(X, U) := (X.presheaf.map (homOfLE le_top).op).hom
  have hchart (J : Ideal A) : (schemeExtendedIdeal a J).ideal U = (J.map a).map b :=
    Scheme.IdealSheafData.ofIdealTop_ideal (J.map a) U
  rw [hchart (I ^ n)]
  change ((I ^ n).map a).map b = ((schemeExtendedIdeal a I).ideal U) ^ n
  rw [hchart I, Ideal.map_pow, Ideal.map_pow]

variable {B : Type u} [CommRing B] (J : Ideal B)
theorem actualReesExtendedPower_eq_pow (n : ℕ) :
    actualReesExtendedPower J n = (actualReesExtendedPower J 1) ^ n := by
  let a₀ : B →+* Γ(Proj (ReesG J), ⊤) := algebraMap B (reesProjGamma J)
  simpa only [actualReesExtendedPower, pow_one] using schemeExtendedIdeal_pow a₀ J n

end
end BiranII
