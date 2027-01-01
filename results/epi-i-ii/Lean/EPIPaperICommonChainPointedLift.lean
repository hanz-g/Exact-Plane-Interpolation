import EPIPaperICommonChainCubicFlags

/-! Interpolation on four branches and the marked thickening with an exact pole. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Polynomial Finset
variable {R : Type*} [CommRing R] {x y u v t : R} {i j m n : ℕ}

section
/-! Prescribe the direction to any jet order while retaining the four simple flag values. -/
variable {K : Type*} [Field K] {p a b c d : K}

def correct (p a b c d : K) (n : ℕ) :=
  C (-((a-p)^n)⁻¹) * pick b c d a +
  C (-((c-p)^n)⁻¹) * pick a b d c +
  C (-2*((d-p)^n)⁻¹) * pick a b c d

def hermite (p a b c d : K) (n : ℕ) :=
  1 + (X-C p)^n * correct p a b c d n

structure Points (p a b c d : K) : Prop where
  ap : a ≠ p
  bp : b ≠ p
  cp : c ≠ p
  dp : d ≠ p
  ba : b ≠ a
  ca : c ≠ a
  da : d ≠ a
  cb : c ≠ b
  db : d ≠ b
  dc : d ≠ c

theorem hermite_deg (n : ℕ) :
    (hermite p a b c d n).natDegree ≤ n+3 := by
  have base (r x y u v : K) : (C r * pick x y u v).natDegree ≤ 3 :=
    natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact pick_three ..)
  apply (natDegree_add_le _ _).trans
  refine max_le (by rw [natDegree_one];omega) (natDegree_mul_le.trans (Nat.add_le_add ?_ ?_))
  · rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  exact (natDegree_add_le _ _).trans
    (max_le ((natDegree_add_le _ _).trans (max_le (base ..) (base ..))) (base ..))

theorem Points.hermite_test (h : Points p a b c d) (n : ℕ) :
    Switches (hermite p a b c d n) a b c d ∧ (X-C p)^n ∣ 1-hermite p a b c d n := by
  have e (x : K) (hx : x ≠ p) : (x-p)^n * ((x-p)^n)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hx))
  refine ⟨?_,by rw [hermite,sub_add_cancel_left];exact dvd_neg.mpr (dvd_mul_right ..)⟩
  constructor <;> rw [dvd_iff_isRoot,IsRoot.def] <;>
    simp only [hermite,correct,eval_sub,eval_one,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  · rw [pick_hit b c d a h.ba.symm h.ca.symm h.da.symm]
    simp [pick,e a h.ap]
  · simp [pick]
  · rw [pick_hit a b d c h.ca h.cb h.dc.symm]
    simp [pick,e c h.cp]
  rw [pick_hit a b c d h.da h.db h.dc]
  simp only [pick,eval_mul,eval_C,eval_sub,eval_X,sub_self,mul_zero,
    add_zero,zero_add,mul_one]
  linear_combination -2*(e d h.dp)
end

section
/-! Hermite interpolation with any prescribed sufficiently large pole at the auxiliary section. -/
variable {K : Type*} [Field K] {p a b c d : K}

def extra (p a b c d : K) (n j : ℕ) :=
  (X-C p)^n * (X-C a) * (X-C b) * (X-C c) * (X-C d) * X^j

theorem extra_properties (n j : ℕ) :
    (extra p a b c d n j).Monic ∧ (extra p a b c d n j).natDegree = n+4+j := by
  have hp := (monic_X_sub_C p).pow n
  have ha := hp.mul (monic_X_sub_C a)
  have hb := ha.mul (monic_X_sub_C b)
  have hc := hb.mul (monic_X_sub_C c)
  have hd := hc.mul (monic_X_sub_C d)
  refine ⟨hd.mul (monic_X_pow j),?_⟩
  rw [extra,hd.natDegree_mul (monic_X_pow j),hc.natDegree_mul (monic_X_sub_C d),
    hb.natDegree_mul (monic_X_sub_C c),ha.natDegree_mul (monic_X_sub_C b),
    hp.natDegree_mul (monic_X_sub_C a),natDegree_pow,natDegree_X_pow]
  simp only [natDegree_X_sub_C,mul_one]

theorem Points.prescribe (h : Points p a b c d) (hn : n+4 ≤ m) :
    ∃ q : K[X], q.Monic ∧ q.natDegree = m ∧
      Switches q a b c d ∧ (X-C p)^n ∣ 1-q := by
  let g := extra p a b c d n (m-(n+4))
  have hg : g.Monic ∧ g.natDegree=m := by
    have u := extra_properties (p:=p) (a:=a) (b:=b) (c:=c) (d:=d) n (m-(n+4))
    exact ⟨u.1,u.2.trans (Nat.add_sub_of_le hn)⟩
  have hu : (hermite p a b c d n).natDegree < g.natDegree :=
    lt_of_le_of_lt (hermite_deg _) (by rw [hg.2];omega)
  obtain ⟨hf,ht⟩ := h.hermite_test n
  refine ⟨hermite p a b c d n + g,hg.1.add_of_right (degree_lt_degree hu),
    (natDegree_add_eq_right_of_natDegree_lt hu).trans hg.2,?_,?_⟩
  · have z₀ (x : K) (hx : x=a ∨ x=b ∨ x=c ∨ x=d) : X-C x ∣ g := by
      rcases hx with rfl|rfl|rfl|rfl <;> rw [dvd_iff_isRoot] <;> simp [IsRoot.def,g,extra]
    constructor
    · exact dvd_add hf.first (z₀ _ (by simp))
    · rw [← sub_sub]
      exact dvd_sub hf.second (z₀ _ (by simp))
    · exact dvd_add hf.third (z₀ _ (by simp))
    rw [← add_assoc]
    exact dvd_add hf.fourth (z₀ _ (by simp))
  rw [← sub_sub]
  apply dvd_sub ht
  unfold g extra
  repeat' apply dvd_mul_of_dvd_left
  exact dvd_refl _
end

section
/-! Along the auxiliary section the cleared numerator reduces to one, and so is a unit in its local ring. -/
variable {K : Type*} [Field K] {p a b c d : K}

theorem numerator_at (ρ : R →+* K) (h : ρ t=0) (q : R[X]) (m : ℕ) :
    ρ (numerator q m t) = (q.map ρ).coeff m := by
  rw [numerator,map_sum,Finset.sum_eq_single m]
  · rw [Nat.sub_self,pow_zero,mul_one,coeff_map]
  · intro i hi he
    have hm : m-i ≠ 0 := by rw [mem_range] at hi;omega
    rw [map_mul,map_pow,h,zero_pow hm,mul_zero]
  simp

theorem Points.arbitrary_lift (h : Points p a b c d) (hn : n+4 ≤ m)
    (ρ : R →+* K) (hρ : Function.Surjective ρ) :
    ∃ q : R[X], q.natDegree ≤ m ∧ Switches (q.map ρ) a b c d ∧
      (X-C p)^n ∣ 1-q.map ρ ∧
      ∀ t : R, ρ t = 0 → ρ (numerator q m t) = 1 := by
  obtain ⟨f,hf,hd,hs,ht⟩ := h.prescribe hn
  obtain ⟨q,hq,hu⟩ := bounded_lift ρ hρ f
  refine ⟨q,hu.trans hd.le,hq ▸ hs,hq ▸ ht,fun t he => ?_⟩
  rw [numerator_at ρ he,hq,← hd,hf.coeff_natDegree]

theorem numerator_unit [IsLocalRing R] (ρ : R →+* K) [IsLocalHom ρ] {q : R[X]}
    (h : ρ (numerator q m t) = 1) : IsUnit (numerator q m t) :=
  isUnit_of_map_unit ρ _ (by rw [h];exact isUnit_one)
end

end
end EPI.FastChain
