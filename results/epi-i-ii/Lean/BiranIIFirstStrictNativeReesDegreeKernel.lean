import BiranIIFirstStrictNativeReesRetraction
import BiranIIFirstPolynomialStrictTransformPower

/-! Actual first strict-component Rees specialization in positive degree.
The parameter τ occurs at degree one, not τ times the same homogeneous
degree. This is the specific coefficient map of the actual first blowup,
with no flat specialization assumption. -/
namespace BiranII.FirstStrictNativeReesDegreeKernel
open Polynomial reesAlgebra
open BiranII.FirstStrictNativeReesRetraction
open BiranII.FirstPolynomialStrictTransformPower
set_option autoImplicit false
noncomputable section
universe u
variable {A : Type u} [CommRing A]
local notation "J" m:arg => (originalFirstStrictPolynomialCentre m)
local notation "G" m:arg => (grade (J m))

theorem original_first_strict_parameter_in_centre (m : Ideal A) :
    (Polynomial.X : Polynomial A) ∈ J m := by
  change (Polynomial.X : Polynomial A) ∈
    m.map (Polynomial.C : A →+* Polynomial A) ⊔ Ideal.span {Polynomial.X}
  exact (show Ideal.span {(Polynomial.X : Polynomial A)} ≤
    m.map (Polynomial.C : A →+* Polynomial A) ⊔ Ideal.span {Polynomial.X} from le_sup_right)
      (Ideal.subset_span (Set.mem_singleton _))

def originalFirstStrictDegreeOneParameter (m : Ideal A) : reesAlgebra (J m) :=
  monomialDegreeOne (original_first_strict_parameter_in_centre m)

theorem original_first_strict_degree_one_parameter_mem (m : Ideal A) :
    originalFirstStrictDegreeOneParameter m ∈ (G m) 1 :=
  monomialDegreeOne_mem_grade _

theorem original_first_strict_degree_one_parameter_maps_zero (m : Ideal A) :
    originalFirstStrictReesSpecialize m (originalFirstStrictDegreeOneParameter m) = 0 := by
  apply Subtype.ext
  change (originalFirstStrictReesSpecialize m (originalFirstStrictDegreeOneParameter m)).val = 0
  change (originalFirstStrictReesSpecialize m
    (monomialDegreeOne (original_first_strict_parameter_in_centre m))).val = 0
  rw [original_first_strict_rees_specialize_readback, coe_monomialDegreeOne,
    Polynomial.map_monomial, Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero,
    Polynomial.monomial_zero_right]

theorem actual_original_first_strict_rees_degree_kernel_factor (m : Ideal A)
    (n : ℕ) (a : reesAlgebra (J m)) (ha : a ∈ (G m) (n+1))
    (hk : originalFirstStrictReesSpecialize m a = 0) :
    ∃ b : reesAlgebra (J m), b ∈ (G m) n ∧
      originalFirstStrictDegreeOneParameter m * b = a := by
  obtain ⟨r,hr,hra⟩ := reesAlgebra.mem_grade_iff.mp ha
  let a' : reesAlgebra (J m) := ⟨Polynomial.monomial (n+1) r, monomial_mem.mpr hr⟩
  have haa : a' = a := Subtype.ext hra
  have hsp := original_first_strict_rees_specialize_monomial m hr
  change (originalFirstStrictReesSpecialize m a').val = Polynomial.monomial (n+1) (r.coeff 0) at hsp
  rw [haa,hk] at hsp
  have h0 : r.coeff 0 = 0 := by
    have e := congrArg (fun q : Polynomial A => q.coeff (n+1)) hsp.symm
    change (Polynomial.monomial (n+1) (r.coeff 0)).coeff (n+1) = (0 : Polynomial A).coeff (n+1) at e
    rwa [Polynomial.coeff_monomial_same,Polynomial.coeff_zero] at e
  have hr' : r ∈ (J m) ^ (n+1) ⊓ RingHom.ker (Polynomial.constantCoeff : Polynomial A →+* A) :=
    ⟨hr,h0⟩
  have he := first_polynomial_center_degree_kernel m n
  change (J m) ^ (n+1) ⊓ RingHom.ker (Polynomial.constantCoeff : Polynomial A →+* A) =
    Ideal.span {(Polynomial.X : Polynomial A)} * (J m)^n at he
  rw [he] at hr'
  obtain ⟨s,hs,hrs⟩ := Ideal.mem_span_singleton_mul.mp hr'
  let b : reesAlgebra (J m) := ⟨Polynomial.monomial n s, monomial_mem.mpr hs⟩
  refine ⟨b,monomial_mem_grade hs,?_⟩
  apply Subtype.ext
  change Polynomial.monomial 1 (Polynomial.X : Polynomial A) * Polynomial.monomial n s = a.val
  rw [Polynomial.monomial_mul_monomial,Nat.add_comm 1 n,hrs,hra]
end
end BiranII.FirstStrictNativeReesDegreeKernel
