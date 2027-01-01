import EPIActualNativePullbackFrameAmbientSection

/-! The field-point functional on a literal inverse-image open reads
the actual pulled section through the composite geometric arrow.
Its evaluation of an actual ring unit inverse is the inverse of the
evaluation of that very unit. -/
noncomputable section
namespace EPI.ActualFieldPointRestrictScalar
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

def actualFieldPointOpenCoeff {K : Type u} [Field K] {X : Scheme.{u}}
    (p : Spec (CommRingCat.of K) ⟶ X) (U : X.Opens)
    (h : (⊤ : (Spec (CommRingCat.of K)).Opens)≤p⁻¹ᵁ U) : Γ(X,U)→+*K :=
  (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.comp (p.appLE U ⊤ h).hom

theorem actual_field_point_open_pulled_coeff {K : Type u} [Field K] {X Y : Scheme.{u}}
    (p : Spec (CommRingCat.of K) ⟶ X) (f : X ⟶ Y) (U : Y.Opens)
    (h : (⊤ : (Spec (CommRingCat.of K)).Opens)≤p⁻¹ᵁ (f⁻¹ᵁ U))
    (r : Γ(Y,U)) :
    actualFieldPointOpenCoeff p (f⁻¹ᵁ U) h (f.app U r) =
      actualFieldPointOpenCoeff (p≫f) U h r := by
  have hApp : f.appLE U (f⁻¹ᵁ U) le_rfl = f.app U :=
    (f.app_eq_appLE (U := U)).symm
  have h₁ := ConcreteCategory.congr_hom hApp r
  have h₂ := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE p f U (f⁻¹ᵁ U) ⊤ le_rfl h) r
  exact (congrArg (actualFieldPointOpenCoeff p (f⁻¹ᵁ U) h) h₁.symm).trans
    (congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom h₂)

theorem actual_field_ringHom_unit_inv {R K : Type u} [CommRing R] [Field K]
    (η : R→+*K) (b : Rˣ) : η (↑b⁻¹ : R)=(η (↑b : R))⁻¹ := by
  have hne : η (↑b : R)≠0 := (b.isUnit.map η).ne_zero
  apply mul_right_cancel₀ hne
  rw [inv_mul_cancel₀ hne,←map_mul,Units.inv_mul,map_one]

end EPI.ActualFieldPointRestrictScalar
