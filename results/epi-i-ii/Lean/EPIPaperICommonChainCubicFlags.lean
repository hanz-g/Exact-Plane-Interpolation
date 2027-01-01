import EPIPaperICommonChainPoleFlags

/-! One cubic separates the starts and the two exchanged ends, with controlled pole order under lifting. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Polynomial Finset
variable {R : Type*} [CommRing R] {x y u v t : R} {i j m n : ℕ}

section
/-! One cubic interpolation gives all four flag values on the central projective line. -/
variable {K : Type*} [Field K]

def pick (a b c x : K) : K[X] :=
  C (((x-a)*(x-b)*(x-c))⁻¹)*((X-C a)*(X-C b)*(X-C c))

theorem pick_hit (a b c x : K) (ha : x≠a) (hb : x≠b) (hc : x≠c) :
    (pick a b c x).eval x = 1 := by
  simp only [pick,eval_mul,eval_C,eval_sub,eval_X]
  exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha)
    (sub_ne_zero.mpr hb)) (sub_ne_zero.mpr hc))

theorem pick_three (a b c x : K) : (pick a b c x).natDegree ≤ 3 := by
  have hed (d : K) : (X-C d).natDegree ≤ 1 :=
    natDegree_sub_le _ _ |>.trans (by rw [natDegree_X,natDegree_C];decide)
  unfold pick
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (hed a) (hed b))) (hed c)

def cubic (a b c d : K) := pick a c d b - pick a c b d

theorem cubic_table (a b c d : K)
    (ba : b ≠ a) (bc : b ≠ c) (bd : b ≠ d) (da : d ≠ a) (dc : d ≠ c) :
    let p := cubic a b c d
    p.natDegree ≤ 3 ∧ p.eval a=0 ∧ p.eval b=1 ∧ p.eval c=0 ∧ p.eval d=-1 := by
  unfold cubic
  refine ⟨natDegree_sub_le _ _ |>.trans (max_le (pick_three ..) (pick_three ..)),?_,?_,?_,?_⟩
  · simp [pick]
  · rw [eval_sub,pick_hit a c d b ba bc bd]
    simp [pick]
  · simp [pick]
  rw [eval_sub,pick_hit a c b d da dc bd.symm]
  simp [pick]
end

section
/-! The cubic gives the correct divisibility after passage to any branch ring. -/
variable {K : Type*} [Field K]

structure Switches (p : K[X]) (a b c d : K) : Prop where
  first : X-C a ∣ p
  second : X-C b ∣ 1-p
  third : X-C c ∣ p
  fourth : X-C d ∣ 1+p

theorem cubic_switches (a b c d : K)
    (ba : b ≠ a) (bc : b ≠ c) (bd : b ≠ d) (da : d ≠ a) (dc : d ≠ c) :
    Switches (cubic a b c d) a b c d := by
  obtain ⟨_,ha,hb,hc,hd⟩ := cubic_table a b c d ba bc bd da dc
  constructor <;> simp only [dvd_iff_isRoot,IsRoot.def,eval_add,eval_one,eval_sub,
    ha,hb,hc,hd,sub_self,add_neg_cancel]

theorem Switches.localizations {p : K[X]} {a b c d : K}
    (h : Switches p a b c d) (φ : K[X] →+* R) :
    φ (X-C a) ∣ φ p ∧ φ (X-C b) ∣ 1-φ p ∧
    φ (X-C c) ∣ φ p ∧ φ (X-C d) ∣ 1+φ p := by
  exact ⟨map_dvd φ h.first,by simpa using map_dvd φ h.second,
    map_dvd φ h.third,by simpa using map_dvd φ h.fourth⟩
end

section
/-! Coefficient lifts never increase the pole order, even over a noncomplete base. -/
variable {K : Type*} [Field K]

theorem bounded_lift (ρ : R →+* K) (hρ : Function.Surjective ρ) (f : K[X]) :
    ∃ p : R[X], p.map ρ = f ∧ p.natDegree ≤ f.natDegree := by
  choose u hu using hρ
  refine ⟨∑ i ∈ range (f.natDegree+1), C (u (f.coeff i)) * X^i,?_,?_⟩
  · rw [Polynomial.map_sum]
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,hu]
    exact f.as_sum_range_C_mul_X_pow.symm
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le ..).trans (Nat.le_of_lt_succ (mem_range.mp hi))

theorem lift_cubic (ρ : R →+* K) (hρ : Function.Surjective ρ)
    (a b c d : K) (ba : b ≠ a) (bc : b ≠ c) (bd : b ≠ d) (da : d ≠ a) (dc : d ≠ c) :
    ∃ p : R[X], p.natDegree ≤ 3 ∧ Switches (p.map ρ) a b c d := by
  obtain ⟨p,hp,hn⟩ := bounded_lift ρ hρ (cubic a b c d)
  exact ⟨p,hn.trans (cubic_table a b c d ba bc bd da dc).1,
    hp ▸ cubic_switches a b c d ba bc bd da dc⟩

def numerator (p : R[X]) (n : ℕ) (t : R) :=
  ∑ i ∈ range (n+1), p.coeff i*t^(n-i)

theorem clear_pole {p : R[X]} (hp : p.natDegree ≤ n) {S : Type*} [CommRing S]
    (φ : R →+* S) {a : S} (ha : φ t * a = 1) :
    φ (numerator p n t) = (φ t)^n * p.eval₂ φ a := by
  rw [numerator, map_sum,congrArg (fun f : R[X] => f.eval₂ φ a)
    (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)),eval₂_finsetSum,mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [map_mul,map_pow,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
  have hc : (φ t)^n*a^i=(φ t)^(n-i) := by
    calc
      _ = (φ t)^(n-i)*(φ t*a)^i := by
        rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]
      _ = _ := by rw [ha,one_pow,mul_one]
  rw [mul_left_comm,hc]
end

end
end EPI.FastChain
