import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Actual primitive polynomial coordinates of a finite family in the
rational function field. Clear a common denominator and divide the
actual finite polynomial gcd. Every numerator is multiplied by the
same nonzero rational function, so a basis retains independence and
the actual primitive family has no common nonunit polynomial divisor. -/
namespace EPI.NativeGenericMovingMember
open MvPolynomial
open scoped BigOperators nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {n m : ℕ}
private abbrev P (k : Type u) [Field k] (n : ℕ) := MvPolynomial (Fin n) k
private abbrev K (k : Type u) [Field k] (n : ℕ) := FractionRing (P k n)

/-- Primitive polynomial coordinates in the actual fraction field of
the polynomial ring, scaled by one common nonzero rational function. -/
theorem actual_primitive_fraction_polynomial_family
    (r : Fin (m+1) → K k n) (hr : ∃ i, r i ≠ 0) :
    ∃ scale : K k n, scale ≠ 0 ∧
      ∃ c : Fin (m+1) → P k n,
        (∀ i, algebraMap (P k n) (K k n) (c i) = scale * r i) ∧
        ∀ d : P k n, (∀ i, d ∣ c i) → IsUnit d := by
  classical
  let _ : StrongNormalizationMonoid (P k n) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid (P k n) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (P k n)
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (M := (P k n)⁰) r
  let a (i : Fin (m+1)) : P k n := (hb i).choose
  have ha (i : Fin (m+1)) :
      algebraMap (P k n) (K k n) (a i) = algebraMap (P k n) (K k n) (b : P k n)*r i := by
    have h : algebraMap (P k n) (K k n) (a i) = (b : P k n) • r i :=
      (hb i).choose_spec
    exact h.trans (Algebra.smul_def (b : P k n) (r i))
  let s : Finset (Fin (m+1)) := Finset.univ
  obtain ⟨c,hc,hgcd⟩ := Finset.extract_gcd (s := s) a Finset.univ_nonempty
  let g := s.gcd a
  have hb₀ : algebraMap (P k n) (K k n) (b : P k n) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (P k n) (K k n))).mpr
      (nonZeroDivisors.coe_ne_zero b)
  have hg₀ : g ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := hr
    have ha₀ : a i = 0 := by
      rw [hc i (Finset.mem_univ i),show s.gcd a = 0 from h,zero_mul]
    have he := ha i
    rw [ha₀,map_zero] at he
    exact (mul_ne_zero hb₀ hi) he.symm
  have hgm : algebraMap (P k n) (K k n) g ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (P k n) (K k n))).mpr hg₀
  let scale₀ := algebraMap (P k n) (K k n) (b : P k n) /
    algebraMap (P k n) (K k n) g
  refine ⟨scale₀,div_ne_zero hb₀ hgm,c,?_,?_⟩
  · intro i
    have he : algebraMap (P k n) (K k n) g * algebraMap (P k n) (K k n) (c i) =
        algebraMap (P k n) (K k n) (b : P k n)*r i := by
      change algebraMap (P k n) (K k n) (s.gcd a) * algebraMap (P k n) (K k n) (c i) =
        algebraMap (P k n) (K k n) (b : P k n)*r i
      rw [← map_mul,← hc i (Finset.mem_univ i)]
      exact ha i
    calc
      algebraMap (P k n) (K k n) (c i) =
        (algebraMap (P k n) (K k n) g)⁻¹ *
          (algebraMap (P k n) (K k n) g * algebraMap (P k n) (K k n) (c i)) := by
            rw [← mul_assoc,inv_mul_cancel₀ hgm,one_mul]
      _ = (algebraMap (P k n) (K k n) (b : P k n) /
          algebraMap (P k n) (K k n) g) * r i := by
        rw [he,div_eq_mul_inv,← mul_assoc,
          mul_comm ((algebraMap (P k n) (K k n) g)⁻¹) (algebraMap (P k n) (K k n) (b : P k n))]
      _ = scale₀ * r i := rfl
  · intro d hd
    have h : d ∣ s.gcd c := Finset.dvd_gcd (fun i _ => hd i)
    rw [hgcd] at h
    exact isUnit_iff_dvd_one.mpr h

/-- A finite independent rational family has primitive polynomial
coordinates that are themselves linearly independent over the same
coefficient field. -/
theorem actual_primitive_fraction_polynomial_basis
    (r : Fin (m+1) → K k n) (hr : LinearIndependent k r) :
    ∃ scale : K k n, scale ≠ 0 ∧
      ∃ c : Fin (m+1) → P k n,
        (∀ i, algebraMap (P k n) (K k n) (c i) = scale * r i) ∧
        (∀ d : P k n, (∀ i, d ∣ c i) → IsUnit d) ∧
        LinearIndependent k c := by
  obtain ⟨scale₀,hscale,c,hc,hPrim⟩ :=
    actual_primitive_fraction_polynomial_family r ⟨0,LinearIndependent.ne_zero 0 hr⟩
  let e : K k n ≃ₗ[k] K k n := (Units.mk0 scale₀ hscale).mulLeftLinearEquiv k (K k n)
  have hi : LinearIndependent k (fun i => scale₀ * r i) :=
    hr.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  let f := (IsScalarTower.toAlgHom k (P k n) (K k n)).toLinearMap
  have hEq : f ∘ c = fun i => scale₀*r i := funext hc
  exact ⟨scale₀,hscale,c,hc,hPrim,LinearIndependent.of_comp f (hEq.symm ▸ hi)⟩
end
end EPI.NativeGenericMovingMember
