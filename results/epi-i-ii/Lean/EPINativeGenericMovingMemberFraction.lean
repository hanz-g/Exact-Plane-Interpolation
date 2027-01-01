import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Localization of the actual nonconstant generic moving polynomial.
A prime polynomial of positive plane degree cannot divide a nonzero
coefficient denominator; hence its principal ideal stays prime when
the independent parameter coefficient ring is replaced by its fraction field. -/
namespace EPI.NativeGenericMovingMember
open MvPolynomial
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- No constant denominator can destroy a genuine nonconstant prime. -/
theorem prime_map_fraction_of_positive_degree
    (A K : Type u) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] {n : ℕ}
    (f : MvPolynomial (Fin n) A) (hf : Prime f) (hd : 0 < f.totalDegree) :
    Prime (MvPolynomial.map (algebraMap A K) f) := by
  let M : Submonoid (MvPolynomial (Fin n) A) :=
    (nonZeroDivisors A).map (C : A →+* MvPolynomial (Fin n) A)
  let P : Ideal (MvPolynomial (Fin n) A) := Ideal.span {f}
  have hP : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hf
  have hDisj : Disjoint (M : Set (MvPolynomial (Fin n) A)) (P : Set (MvPolynomial (Fin n) A)) := by
    rw [Set.disjoint_left]
    intro x hx hxP
    change x ∈ (nonZeroDivisors A).map (C : A →+* MvPolynomial (Fin n) A) at hx
    obtain ⟨a,ha,rfl⟩ := Submonoid.mem_map.mp hx
    have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
    have hC0 : (C a : MvPolynomial (Fin n) A) ≠ 0 := by
      intro h
      exact ha0 ((C_injective (Fin n) A) (h.trans (map_zero C).symm))
    change C a ∈ Ideal.span ({f} : Set (MvPolynomial (Fin n) A)) at hxP
    have hdvd : f ∣ C a := Ideal.mem_span_singleton.mp hxP
    have hle := totalDegree_le_of_dvd_of_isDomain hdvd hC0
    rw [totalDegree_C] at hle
    exact (not_le_of_gt hd) hle
  let : IsLocalization M (MvPolynomial (Fin n) K) :=
    MvPolynomial.isLocalization (nonZeroDivisors A) K
  have hMap := IsLocalization.isPrime_of_isPrime_disjoint M (MvPolynomial (Fin n) K) P hP hDisj
  let g : MvPolynomial (Fin n) K := MvPolynomial.map (algebraMap A K) f
  have hG : (Ideal.span ({g} : Set (MvPolynomial (Fin n) K))).IsPrime := by
    change (Ideal.map (algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) K))
      (Ideal.span ({f} : Set (MvPolynomial (Fin n) A)))).IsPrime at hMap
    rw [Ideal.map_span, Set.image_singleton, MvPolynomial.algebraMap_def] at hMap
    exact hMap
  have hg : g ≠ 0 := by
    intro h
    exact hf.ne_zero ((MvPolynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K))
      (h.trans (map_zero (MvPolynomial.map (algebraMap A K))).symm))
  exact (Ideal.span_singleton_prime hg).mp hG

end
end EPI.NativeGenericMovingMember
