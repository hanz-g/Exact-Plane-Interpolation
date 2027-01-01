import EPIPaperISexticOriginalCobleDVRSecondActualConormalPairFrame

/-! Changing a genuine rank-two conormal basis from (tau,g) to the two
normalized Euler rows is invertible when the original scale is a unit.
This is only the linear algebra of the exact row classes; no scheme,
new row, or deformation is chosen here. -/
noncomputable section
namespace EPI.ActualConormalEulerRowLinearBasis
open scoped BigOperators
set_option autoImplicit false
universe u v
variable {A : Type u} [CommRing A]

private def shear (b : Bool) (δ : A) : A×A ≃ A×A :=
  if b then
    { toFun := fun p => (-p.1,δ*p.1+p.2)
      invFun := fun p => (-p.1,p.2+δ*p.1)
      left_inv := by rintro ⟨a,d⟩; apply Prod.ext <;> simp
      right_inv := by rintro ⟨a,d⟩; apply Prod.ext <;> simp }
  else
    { toFun := fun p => (p.2,p.1+δ*p.2)
      invFun := fun p => (p.2-δ*p.1,p.1)
      left_inv := by rintro ⟨a,d⟩; apply Prod.ext <;> simp
      right_inv := by rintro ⟨a,d⟩; apply Prod.ext <;> simp }

private def scale (u : Aˣ) (c : A) : A×A ≃ A×A where
  toFun p := (p.1-c*p.2,(u:A)*p.2)
  invFun p := (p.1+c*((↑u⁻¹:A)*p.2),(↑u⁻¹:A)*p.2)
  left_inv := by
    rintro ⟨a,d⟩
    have hu : (↑u⁻¹:A)*((u:A)*d)=d := by rw [←mul_assoc,Units.inv_mul,one_mul]
    exact Prod.ext (by dsimp only; rw [hu,sub_add_cancel]) hu
  right_inv := by
    rintro ⟨a,d⟩
    have hu : (u:A)*((↑u⁻¹:A)*d)=d := by rw [←mul_assoc,Units.mul_inv,one_mul]
    exact Prod.ext (by dsimp only; rw [add_sub_cancel_right]) hu

/-- The coordinates of the actual two normalized rows relative to the
ordered pair (tau,g). Finite: (a*g-c*tau, tau+δ(a*g-c*tau)).
Reciprocal: (δ(a*g-c*tau)-tau, a*g-c*tau). -/
def EulerConormalRowCoefficients (b : Bool) (i : Fin 2) (a c δ : A) : A×A :=
  if b then
    if i=0 then (-1-δ*c,δ*a) else (-c,a)
  else
    if i=0 then (-c,a) else (1-δ*c,δ*a)

private def coefficientMap (b : Bool) (u : Aˣ) (c δ : A) : A×A ≃ A×A :=
  (shear b δ).trans (scale u c)

theorem actual_Euler_conormal_coefficient_map_read (b : Bool)
    (u : Aˣ) (c δ : A) (p : A×A) :
    coefficientMap b u c δ p =
      p.1 • EulerConormalRowCoefficients b 0 (u:A) c δ +
      p.2 • EulerConormalRowCoefficients b 1 (u:A) c δ := by
  rcases p with ⟨a,d⟩
  cases b
  · apply Prod.ext <;>
      simp [coefficientMap,shear,scale,EulerConormalRowCoefficients,smul_eq_mul] <;> ring
  · apply Prod.ext <;>
      simp [coefficientMap,shear,scale,EulerConormalRowCoefficients,smul_eq_mul] <;> ring

variable {M : Type v} [AddCommGroup M] [Module A M]

/-- The same basis changed by the literal two Euler coefficient rows.
Any actual native conormal rank-two frame can be used as e. -/
theorem actual_Euler_conormal_rows_bijective (e : (A×A) ≃ₗ[A] M)
    (b : Bool) (u : Aˣ) (c δ : A) :
    Function.Bijective (fun p : A×A =>
      p.1 • e (EulerConormalRowCoefficients b 0 (u:A) c δ) +
      p.2 • e (EulerConormalRowCoefficients b 1 (u:A) c δ)) := by
  have h : (fun p : A×A => e (coefficientMap b u c δ p)) =
      (fun p : A×A =>
      p.1 • e (EulerConormalRowCoefficients b 0 (u:A) c δ) +
      p.2 • e (EulerConormalRowCoefficients b 1 (u:A) c δ)) := by
    funext p
    exact (congrArg e (actual_Euler_conormal_coefficient_map_read b u c δ p)).trans
      ((e.map_add _ _).trans (congrArg₂ (·+·) (e.map_smul _ _) (e.map_smul _ _)))
  exact (congrArg Function.Bijective h).mp (e.bijective.comp (coefficientMap b u c δ).bijective)

end EPI.ActualConormalEulerRowLinearBasis
