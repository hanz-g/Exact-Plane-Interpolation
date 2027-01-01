import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! Generic member of a primitive moving linear system, before extending
the coefficient field. A primitive affine-linear polynomial in independent
parameters is irreducible over its coefficient domain. This is the first
actual factorization step replacing the need for Bertini in Paper II 11.3. -/
namespace EPI.NativeGenericMovingMember
open MvPolynomial
open Finset
set_option autoImplicit false
noncomputable section

universe u
variable {R : Type u} [CommRing R] {n : ℕ}

def affineMember (c₀ : R) (c : Fin n → R) : MvPolynomial (Fin n) R :=
  C c₀ + ∑ i, monomial (Finsupp.single i 1) (c i)

theorem affineMember_coeff_zero (c₀ : R) (c : Fin n → R) :
    (affineMember c₀ c).coeff 0 = c₀ := by
  classical
  simp [affineMember]

theorem affineMember_coeff_single (c₀ : R) (c : Fin n → R) (i : Fin n) :
    (affineMember c₀ c).coeff (Finsupp.single i 1) = c i := by
  classical
  have hz : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 :=
    (Finsupp.single_ne_zero.mpr Nat.one_ne_zero).symm
  simp [affineMember, Finsupp.single_eq_single_iff, hz]

theorem affineMember_totalDegree_one (c₀ : R) (c : Fin n → R)
    (h : ∃ i, c i ≠ 0) : (affineMember c₀ c).totalDegree = 1 := by
  classical
  have hBound (s : Finset (Fin n)) :
      (∑ i ∈ s, monomial (Finsupp.single i 1) (c i) : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hMono : (monomial (Finsupp.single i 1) (c i) : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
        simpa using totalDegree_monomial_le (Finsupp.single i 1) (c i)
      exact (totalDegree_add _ _).trans (max_le hMono ih)
  apply le_antisymm
  · unfold affineMember
    exact (totalDegree_add _ _).trans (max_le (by simp) (hBound univ))
  · obtain ⟨i, hi⟩ := h
    have hs : Finsupp.single i 1 ∈ (affineMember c₀ c).support :=
      mem_support_iff.mpr (by rw [affineMember_coeff_single]; exact hi)
    simpa using le_totalDegree hs

private theorem unit_of_constant_factor
    (c₀ : R) (c : Fin n → R)
    (hPrim : ∀ r : R, r ∣ c₀ → (∀ i, r ∣ c i) → IsUnit r)
    (p q : MvPolynomial (Fin n) R)
    (hd : p.totalDegree = 0) (heq : affineMember c₀ c = p * q) :
    IsUnit p := by
  have hp : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hd
  have hDiv : C (p.coeff 0) ∣ affineMember c₀ c :=
    ⟨q, heq.trans (congrArg (fun a : MvPolynomial (Fin n) R => a * q) hp)⟩
  have hAll := (C_dvd_iff_dvd_coeff (p.coeff 0) (affineMember c₀ c)).mp hDiv
  have h₀ : p.coeff 0 ∣ c₀ := by
    have hc := hAll 0
    rwa [affineMember_coeff_zero] at hc
  have hc (i : Fin n) : p.coeff 0 ∣ c i := by
    have hi := hAll (Finsupp.single i 1)
    rwa [affineMember_coeff_single] at hi
  have hu := hPrim (p.coeff 0) h₀ hc
  rw [hp]
  exact hu.map (C : R →+* MvPolynomial (Fin n) R)

/-- An actual primitive affine generic section is irreducible as a
polynomial in all independent parameters; common divisors of its true
coefficients are the only possible degree-zero factors. -/
theorem affineMember_irreducible [IsDomain R] (c₀ : R) (c : Fin n → R)
    (h : ∃ i, c i ≠ 0)
    (hPrim : ∀ r : R, r ∣ c₀ → (∀ i, r ∣ c i) → IsUnit r) :
    Irreducible (affineMember c₀ c) := by
  have hd := affineMember_totalDegree_one c₀ c h
  have hn : affineMember c₀ c ≠ 0 := by
    intro hz
    rw [hz,totalDegree_zero] at hd
    exact Nat.zero_ne_one hd
  refine ⟨?_,?_⟩
  · intro hu
    have hz := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [hd] at hz
    exact Nat.one_ne_zero hz
  · intro p q hpq
    have hp : p ≠ 0 := fun z => hn (by rw [hpq,z,zero_mul])
    have hq : q ≠ 0 := fun z => hn (by rw [hpq,z,mul_zero])
    have hs : p.totalDegree + q.totalDegree = 1 := by
      rw [← totalDegree_mul_of_isDomain hp hq, ← hpq, hd]
    by_cases hp0 : p.totalDegree = 0
    · exact Or.inl (unit_of_constant_factor c₀ c hPrim p q hp0 hpq)
    · have hq0 : q.totalDegree = 0 := by omega
      exact Or.inr (unit_of_constant_factor c₀ c hPrim q p hq0 (hpq.trans (mul_comm _ _)))

end
end EPI.NativeGenericMovingMember
