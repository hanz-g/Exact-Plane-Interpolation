import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Actual Galois descent of the normalized factor-orbit product.
Coefficients fixed by every finite-Galois automorphism descend. If a
factor of the scalar extension of an irreducible base polynomial is
fixed as a literal polynomial, its quotient is fixed too, so the
factorization descends and must be trivial. -/
namespace EPI.NativeGenericMovingMember
open MvPolynomial
set_option autoImplicit false
noncomputable section
universe u
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
variable {n : ℕ}

/-- The base polynomial has unchanged coefficients under every Galois
automorphism, as an actual equality of multivariate polynomials. -/
theorem base_polynomial_fixed (p : MvPolynomial (Fin n) F)
    (g : E ≃ₐ[F] E) :
    MvPolynomial.map g.toAlgHom.toRingHom (MvPolynomial.map (algebraMap F E) p) =
      MvPolynomial.map (algebraMap F E) p := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_map]
  exact g.commutes (p.coeff d)

variable [FiniteDimensional F E] [IsGalois F E]

/-- A polynomial fixed by all coefficient automorphisms of a finite
Galois extension is the image of a polynomial over the base field. -/
theorem fixed_polynomial_descends (p : MvPolynomial (Fin n) E)
    (h : ∀ g : E ≃ₐ[F] E, MvPolynomial.map g.toAlgHom.toRingHom p = p) :
    ∃ q : MvPolynomial (Fin n) F, MvPolynomial.map (algebraMap F E) q = p := by
  apply (mem_range_map_iff_coeffs_subset (f := algebraMap F E)).mpr
  intro a ha
  obtain ⟨d,_,rfl⟩ := mem_coeffs_iff.mp ha
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (p.coeff d)).mpr
  intro g
  have he := congrArg (fun q : MvPolynomial (Fin n) E => q.coeff d) (h g)
  change (MvPolynomial.map g.toAlgHom.toRingHom p).coeff d = p.coeff d at he
  rwa [coeff_map] at he

/-- No nontrivial factor of an irreducible base polynomial may be fixed
as a literal polynomial under every conjugation.  In particular this
is the descent obstruction for a proper normalized orbit product. -/
theorem fixed_divisor_of_irreducible_trivial
    (p : MvPolynomial (Fin n) F) (hp : Irreducible p)
    (u v : MvPolynomial (Fin n) E)
    (hprod : MvPolynomial.map (algebraMap F E) p = u * v)
    (hu : ∀ g : E ≃ₐ[F] E, MvPolynomial.map g.toAlgHom.toRingHom u = u) :
    IsUnit u ∨ IsUnit v := by
  let m : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) E :=
    MvPolynomial.map (algebraMap F E)
  have hm : Function.Injective m :=
    MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective F E)
  have hp0 : m p ≠ 0 := fun h => hp.ne_zero (hm (h.trans (map_zero m).symm))
  have hu0 : u ≠ 0 := by
    intro h
    apply hp0
    rw [show m p = u*v from hprod,h,zero_mul]
  have hv (g : E ≃ₐ[F] E) : MvPolynomial.map g.toAlgHom.toRingHom v = v := by
    have hh := congrArg (MvPolynomial.map g.toAlgHom.toRingHom) hprod
    change MvPolynomial.map g.toAlgHom.toRingHom (MvPolynomial.map (algebraMap F E) p) =
      MvPolynomial.map g.toAlgHom.toRingHom (u*v) at hh
    rw [base_polynomial_fixed p g,map_mul,hu g] at hh
    exact mul_left_cancel₀ hu0 (hh.symm.trans hprod)
  obtain ⟨a,ha⟩ := fixed_polynomial_descends u hu
  obtain ⟨b,hb⟩ := fixed_polynomial_descends v hv
  have he : p = a*b := by
    apply hm
    rw [map_mul,show m a = u from ha,show m b = v from hb]
    exact hprod
  obtain h | h := hp.isUnit_or_isUnit he
  · exact Or.inl ((ha : m a = u) ▸ h.map m)
  · exact Or.inr ((hb : m b = v) ▸ h.map m)

end
end EPI.NativeGenericMovingMember
