import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-! I, §7.5. Construct a primitive polynomial pair with arbitrary finite vector jets over any infinite field. A single pencil avoids all residual base points. -/

namespace EPI.FastChain.Interpolation
noncomputable section
set_option autoImplicit false
open Polynomial UniqueFactorizationMonoid
universe u
variable {K : Type u} [Field K] {a b m f g : K[X]} {d e : ℕ}

section
/-! Over any infinite field finitely many prime divisors of the first column exclude only finitely many shifts in the second column. -/
theorem pencil [Infinite K] (hf : f ≠ 0)
    (primitive : ∀ q : K[X], Irreducible q → q ∣ f → q ∣ m → ¬q ∣ b) :
    ∃ c : K, IsCoprime f (b + C c * m) := by
  classical
  let bad (q : K[X]) : Set K := {c | q ∣ b + C c * m}
  let primes := (normalizedFactors f).toFinset
  have hs : ∀ q ∈ primes, (bad q).Finite := by
    intro q hq
    obtain ⟨i,_,v⟩ := (mem_normalizedFactors_iff' hf).mp (Multiset.mem_toFinset.mp hq)
    apply Set.Subsingleton.finite
    intro c hc d hd
    change q ∣ b + C c * m at hc
    change q ∣ b + C d * m at hd
    by_contra ne
    have t := dvd_sub hc hd
    rw [add_sub_add_left_eq_sub,← sub_mul,← map_sub] at t
    have h : q ∣ m := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).dvd_mul_left.mp t
    exact primitive q i v h ((dvd_add_left (dvd_mul_of_dvd_right h (C c))).mp hc)
  obtain ⟨c,hc⟩ := (primes.finite_toSet.biUnion (t:=bad) hs).exists_notMem
  refine ⟨c,isCoprime_of_irreducible_dvd (fun h => hf h.1) ?_⟩
  intro q i u v
  have hq : normalize q ∈ primes := Multiset.mem_toFinset.mpr
    ((mem_normalizedFactors_iff' hf).mpr
      ⟨irreducible_normalize_iff.mpr i,normalize_idem _,normalize_dvd_iff.mpr u⟩)
  exact hc (Set.mem_biUnion hq (normalize_dvd_iff.mpr v : normalize q ∣ b + C c * m))
end

section
/-! An arbitrary primitive vector jet over a monic divisor has a coprime polynomial representative with one column of exact prescribed degree, monic at infinity. -/
def Primitive (m a b : K[X]) : Prop :=
  ∀ q : K[X], Irreducible q → q ∣ m → q ∣ a → ¬q ∣ b

theorem add_multiple (a m y : K[X]) : m ∣ m * y + a %ₘ m - a := by
  rw [modByMonic_eq_sub_mul_div,← add_sub_assoc,sub_right_comm,add_sub_cancel_right]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem interpolate [Infinite K] (hm : m.Monic) (hm' : m ≠ 1) (h : Primitive m a b)
    (hd : m.natDegree ≤ d) :
    ∃ f g : K[X], m ∣ f - a ∧ m ∣ g - b ∧ f.Monic ∧ f.natDegree = d ∧
      g.natDegree ≤ m.natDegree ∧ IsCoprime f g := by
  let l := m * X^(d-m.natDegree)
  let f := l + a %ₘ m
  have hh : l.natDegree = d := by
    unfold l
    rw [hm.natDegree_mul (monic_X_pow _),natDegree_X_pow,Nat.add_sub_of_le hd]
  have hs : (a %ₘ m).natDegree < l.natDegree :=
    by rw [hh]; exact (natDegree_modByMonic_lt a hm hm').trans_le hd
  have u : m ∣ f - a := add_multiple a m _
  have mf : f.Monic := (hm.mul (monic_X_pow _)).add_of_left (degree_lt_degree hs)
  have v : m ∣ b %ₘ m - b := by simpa using add_multiple b m 0
  have hp : ∀ q : K[X], Irreducible q → q ∣ f → q ∣ m → ¬q ∣ b %ₘ m := by
    intro q i x y z
    have ha := (dvd_sub_right x).mp (y.trans u)
    have hb := (dvd_sub_right z).mp (y.trans v)
    exact h q i y ha hb
  obtain ⟨c,hc⟩ := pencil mf.ne_zero hp
  refine ⟨f,b %ₘ m + C c * m,u,?_,mf,(natDegree_add_eq_left_of_natDegree_lt hs).trans hh,?_,hc⟩
  · rw [mul_comm (C c),add_comm]
    exact add_multiple b m _
  · exact (natDegree_add_le _ _).trans
      (max_le (natDegree_modByMonic_lt b hm hm').le (natDegree_C_mul_le _ _))
end

section
/-! Simultaneously realize any finite list of vector components modulo pairwise coprime branch conditions. -/
theorem simultaneous {ι R : Type*} [CommRing R] (s : Finset ι)
    (p a : ι → R) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (p i) (p j)) :
    ∃ f : R, ∀ i ∈ s, p i ∣ f - a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf⟩ := ih (fun j hj k hk => h j (by simp [hj]) k (by simp [hk]))
    have hc : IsCoprime (p i) (∏ j ∈ s, p j) := IsCoprime.prod_right fun j hj =>
      h i (by simp) j (by simp [hj]) (fun u => hi (u ▸ hj))
    obtain ⟨u,v,t⟩ := hc
    let r := a i + u * p i * (f - a i)
    have e : r - f = -(v * (∏ j ∈ s, p j) * (f - a i)) := by
      have y : u * p i = 1 - v * (∏ j ∈ s, p j) := eq_sub_of_add_eq t
      dsimp [r]
      rw [y]
      ring
    refine ⟨r,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · dsimp [r]
      rw [add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · rw [← sub_add_sub_cancel r f,e]
      exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p hj) _) _)) (hf j hj)
end

section
/-! Realize all branch values and marked jets by a single primitive residue class. No local trivialization is required away from these points. -/
variable {ι : Type*} [Fintype ι] (x : ι → K) (n : ι → ℕ)
    (A B : ι → K[X])

def modulus := ∏ i, (X - C (x i)) ^ n i

theorem modulus_monic : (modulus x n).Monic :=
  monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (x i)).pow _)

theorem modulus_degree : (modulus x n).natDegree = ∑ i, n i := by
  rw [modulus,natDegree_prod _ _ (fun i _ => ((monic_X_sub_C (x i)).pow _).ne_zero)]
  simp [natDegree_pow]

theorem fit (inj : Function.Injective x) :
    ∃ a : K[X], ∀ i, (X - C (x i)) ^ n i ∣ a - A i := by
  obtain ⟨a,h⟩ := simultaneous Finset.univ (fun i => (X - C (x i)) ^ n i) A
    (fun i _ j _ ne => (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (inj.ne ne)).isUnit).pow)
  exact ⟨a,fun i => h i (Finset.mem_univ i)⟩

theorem primitive_at_support (hn : ∀ i, 0 < n i)
    (unit : ∀ i, (A i).eval (x i) ≠ 0 ∨ (B i).eval (x i) ≠ 0)
    (u : ∀ i, (X - C (x i)) ^ n i ∣ a - A i)
    (v : ∀ i, (X - C (x i)) ^ n i ∣ b - B i) : Primitive (modulus x n) a b := by
  intro q hq hm ha hb
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hm
  have y := (hq.associated_of_dvd (irreducible_X_sub_C (x i)) (hq.prime.dvd_of_dvd_pow hi)).dvd'
  have k := dvd_pow_self (X - C (x i)) (hn i).ne'
  have ua := (dvd_sub_right (y.trans ha)).mp (k.trans (u i))
  have ub := (dvd_sub_right (y.trans hb)).mp (k.trans (v i))
  exact (unit i).elim (fun t => t (dvd_iff_isRoot.mp ua)) (fun t => t (dvd_iff_isRoot.mp ub))
end

end
end EPI.FastChain.Interpolation
