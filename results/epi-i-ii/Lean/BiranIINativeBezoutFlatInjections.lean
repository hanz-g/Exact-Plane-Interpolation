import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Torsion-free affine algebra over the actual one-dimensional PID base.
No domain or integrality assumption on the coefficient algebra or Rees chart. -/
namespace BiranII.NativeBezoutFlatInjections
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u v w

theorem actual_flat_ringhom_of_injective_comp_over_bezout
    {P : Type u} [CommRing P] [IsDomain P] [IsBezout P]
    {A : Type v} [CommRing A] {B : Type w} [CommRing B]
    (f : P →+* A) (g : A →+* B) (hg : Function.Injective g)
    (h : (g.comp f).Flat) : f.Flat := by
  let _ : Algebra P A := f.toAlgebra
  let _ : Algebra P B := (g.comp f).toAlgebra
  let _ : Module.Flat P B := h
  let _ : Module.IsTorsionFree P B := inferInstance
  have hSMul (r : P) (a : A) : g (r • a) = r • g a :=
    g.map_mul (f r) a
  let hTF : Module.IsTorsionFree P A :=
    Function.Injective.moduleIsTorsionFree g hg hSMul
  exact (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp hTF)

theorem actual_flat_polynomial_constant_comp_over_bezout
    {P : Type u} [CommRing P] [IsDomain P] [IsBezout P]
    {A : Type v} [CommRing A] (f : P →+* A) (hf : f.Flat) :
    ((Polynomial.C : A →+* Polynomial A).comp f).Flat := by
  let b : Module.Basis ℕ A (Polynomial A) :=
    .ofRepr (AddMonoidAlgebra.coeffLinearEquiv _)
  let _ : Module.Free A (Polynomial A) := Module.Free.of_basis b
  have hC : (Polynomial.C : A →+* Polynomial A).Flat := by
    rw [← Polynomial.algebraMap_eq, RingHom.flat_algebraMap_iff]
    infer_instance
  exact hf.comp hC

theorem actual_flat_polynomial_field_coeff_map
    (k : Type u) [Field k] (A : Type v) [CommRing A] [Algebra k A] [Nontrivial A] :
    (Polynomial.mapRingHom (algebraMap k A)).Flat := by
  let _ : Algebra (Polynomial k) (Polynomial A) :=
    (Polynomial.mapRingHom (algebraMap k A)).toAlgebra
  have hTF : Module.IsTorsionFree (Polynomial k) (Polynomial A) := ⟨fun f hf => by
    have hf₀ : f ≠ 0 := isRegular_iff_ne_zero.mp hf
    have hu : IsUnit f.leadingCoeff := isUnit_iff_ne_zero.mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hf₀)
    have hp : IsUnit (f.map (algebraMap k A)).leadingCoeff := by
      rw [Polynomial.leadingCoeff_map_eq_of_isUnit_leadingCoeff _ hu]
      exact hu.map (algebraMap k A)
    have hReg : IsRegular (f.map (algebraMap k A)) :=
      isRegular_iff_mem_nonZeroDivisors.mpr (Polynomial.mem_nonZeroDivisors_of_leadingCoeff hp.mem_nonZeroDivisors)
    exact hReg.left⟩
  exact (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp hTF)

end
end BiranII.NativeBezoutFlatInjections
