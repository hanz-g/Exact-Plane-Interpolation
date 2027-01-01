import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Basic.Countable.Basic

/-! Countability of the actual affine coordinate rings on a finite-type
scheme over a countable ring. In particular, the actual affine base of a
Noetherian finite-presentation model over the terminal scheme has countable
global sections. No existence of a proper model is assumed or asserted. -/
namespace BiranII.NativeCountableAffineStage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_affine_open_sections_countable
    (R : Type u) [CommRing R] [Countable R]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of R)) [LocallyOfFiniteType p]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    Countable Γ(Y,U) := by
  let c := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
  let r := p.appLE ⊤ U (show U ≤ p ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens) by
    rw [p.preimage_top]; exact le_top)
  let ρ : R →+* Γ(Y,U) := r.hom.comp c.hom
  have hFin : ρ.FiniteType := by
    have hR : r.hom.FiniteType :=
      p.finiteType_appLE (isAffineOpen_top _) hU _
    have hCSurj : Function.Surjective c.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective
    have hC : c.hom.FiniteType := RingHom.FiniteType.of_surjective _ hCSurj
    exact hR.comp hC
  let _ : Algebra R Γ(Y,U) := ρ.toAlgebra
  let _ : Algebra.FiniteType R Γ(Y,U) := hFin
  obtain ⟨n, φ, hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'').mp
    (inferInstance : Algebra.FiniteType R Γ(Y,U))
  let _ : Countable (Fin n →₀ ℕ) :=
    Countable.of_equiv (Fin n → ℕ) Finsupp.equivFunOnFinite.symm
  let _ : Countable (MvPolynomial (Fin n) R) :=
    inferInstanceAs (Countable (AddMonoidAlgebra R (Fin n →₀ ℕ)))
  exact hφ.countable

theorem actual_native_finite_stage_global_sections_countable
    (S : Scheme.{u}) [IsAffine S]
    [LocallyOfFinitePresentation (terminal.from S)] :
    Countable Γ(S,⊤) := by
  let e : (⊤_ Scheme.{u}) ≅ Spec (.of (ULift.{u} ℤ)) :=
    (terminalIsTerminal : IsTerminal (⊤_ Scheme.{u})).uniqueUpToIso
      specULiftZIsTerminal
  let p : S ⟶ Spec (.of (ULift.{u} ℤ)) := terminal.from S ≫ e.hom
  let _ : LocallyOfFinitePresentation p :=
    inferInstanceAs (LocallyOfFinitePresentation (terminal.from S ≫ e.hom))
  let _ : LocallyOfFiniteType p := inferInstance
  exact actual_native_affine_open_sections_countable (ULift.{u} ℤ)
    p ⊤ (isAffineOpen_top S)

end
end BiranII.NativeCountableAffineStage
