import EPIPaperICommonChainDoubleCover

/-! Single branch flags preserve all pole lattices and all integral leading values. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Polynomial Finset
variable {R : Type*} [CommRing R] {x y u v t : R} {i j m n : ℕ}

section
/-! Losing high-weight factors costs the same number of orders along the branch. -/
theorem scaled_coeff (p : R[X]) (t : R) (i : ℕ) :
    (p.comp (C t*X)).coeff i = (p.coeff i)*t^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,
      ← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst n; rfl
    rw [zero_mul]

def pairTerm (u v x y : R) (m j : ℕ) :=
  (C x+C y*X)^j*(C u+C v*X)^m

theorem coeff_order [IsDomain R] (ht : t ≠ 0) (h : t ∣ x)
    (u v y : R) (m j i : ℕ) :
    t^(j-i) ∣ (pairTerm u v x y m j).coeff i := by
  by_cases hij : j ≤ i
  · simp [Nat.sub_eq_zero_of_le hij]
  obtain ⟨w,rfl⟩ := h
  let q := (C w+C y*X)^j*(C u+C v*(C t*X))^m
  have he : (pairTerm u v (t*w) y m j).comp (C t*X) = C (t^j)*q := by
    simp only [pairTerm,mul_comp,pow_comp,add_comp,C_comp,X_comp,map_mul]
    rw [show C t*C w+C y*(C t*X) = C t*(C w+C y*X) by ring,
      mul_pow,map_pow,mul_assoc]
  have hp := scaled_coeff (pairTerm u v (t*w) y m j) t i
  rw [he,coeff_C_mul] at hp
  exact ⟨q.coeff i,mul_right_cancel₀ (pow_ne_zero i ht) (by
    rw [← hp,mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega)])⟩
end

section
/-! Adjacent floor bounds control every entry. Integral output poles have a strict reserve off the diagonal. -/
def ramp (z s : ℚ) (i : ℕ) := z + i*s

def loss (H : ℤ) (z s : ℚ) (i : ℕ) := (H-⌊ramp z s i⌋).toNat

variable {z s : ℚ} {H : ℤ}

theorem ramp_lt (hs : 0 < s) (hu : s < 1) (h : j ≠ i) :
    ramp z s j < ramp z s i + ↑(j-i : ℕ) := by
  unfold ramp
  rcases lt_or_gt_of_ne h with hj|hj
  · rw [Nat.sub_eq_zero_of_le hj.le,Nat.cast_zero,add_zero]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hj) hs) _
  rw [Nat.cast_sub hj.le]
  have hm : (i:ℚ) < j := by exact_mod_cast hj
  nlinarith only [mul_lt_mul_of_pos_left hu (sub_pos.mpr hm)]

theorem loss_le (hs : 0 < s) (hu : s < 1) (H : ℤ) (z : ℚ) (i j : ℕ) :
    loss H z s i ≤ loss H z s j + (j-i) := by
  by_cases h : j=i
  · subst j; simp
  have ht := Int.floor_mono (ramp_lt (z:=z) hs hu h).le
  rw [Int.floor_add_natCast] at ht
  unfold loss
  omega

theorem loss_strict (hs : 0 < s) (hu : s < 1) (h : j ≠ i)
    (hh : ⌊ramp z s i⌋ ≤ H) (he : ramp z s i = (⌊ramp z s i⌋:ℚ)) :
    loss H z s i + 1 ≤ loss H z s j + (j-i) := by
  have hm := lt_of_le_of_lt (Int.floor_le _) (ramp_lt (z:=z) hs hu h)
  rw [he] at hm
  have ht : ⌊ramp z s j⌋ < ⌊ramp z s i⌋ + ((j-i:ℕ):ℤ) := by exact_mod_cast hm
  unfold loss
  omega
end

section
/-! At a fixed column the diagonal change is its ordinary monomial scalar modulo the local parameter. -/
theorem pair_initial (u v y : R) (m i : ℕ) :
    (pairTerm u v 0 y m i).coeff i = y^i*u^m := by
  have hh : (X^i*(C u+C v*X)^m).coeff i = u^m := by
    have he := coeff_X_pow_mul ((C u+C v*X)^m) i 0
    rw [zero_add,coeff_zero_eq_eval_zero] at he
    simpa only [eval_pow,eval_add,eval_C,eval_mul,eval_X,mul_zero,add_zero] using he
  rw [pairTerm,map_zero,zero_add,mul_pow,← map_pow,mul_assoc,coeff_C_mul,hh]

theorem pair_diagonal (u v y : R) (h : t ∣ x) (m i : ℕ) :
    t ∣ (pairTerm u v x y m i).coeff i-y^i*u^m := by
  rw [← pair_initial u v y m i,← coeff_sub]
  have hv : C t ∣ pairTerm u v x y m i-pairTerm u v 0 y m i := by
    rw [pairTerm,pairTerm,← sub_mul,map_zero,zero_add]
    refine dvd_mul_of_dvd_left (dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ _)) _
    rw [add_sub_cancel_right]
    exact map_dvd C h
  obtain ⟨w,hw⟩ := hv
  rw [hw,coeff_C_mul]
  exact dvd_mul_right _ _

def binary (u v x y : R) (a : Fin (n+1) → R) :=
  ∑ j, C (a j) * pairTerm u v x y (n-j.val) j.val

def act (u v x y : R) (a : Fin (n+1) → R) (i : Fin (n+1)) :=
  (binary u v x y a).coeff i.val

theorem act_eq (u v x y : R) (a : Fin (n+1) → R) (i : Fin (n+1)) :
    act u v x y a i = ∑ j, a j*(pairTerm u v x y (n-j.val) j.val).coeff i.val := by
  simp only [act,binary,finsetSum_coeff,coeff_C_mul]
end

section
/-! The flags alone control the entire symmetric power and every leading term used for integral gluing. -/
def Allowed (t : R) (H : ℤ) (z s : ℚ) (a : Fin (n+1) → R) : Prop :=
  ∀ i, t^(loss H z s i.val) ∣ a i

variable [IsDomain R] {z s : ℚ} {H : ℤ} {a : Fin (n+1) → R}

theorem Allowed.map (h : Allowed t H z s a) (ht : t ≠ 0)
    (hs : 0 < s) (hu : s < 1) (u v y : R) (hx : t ∣ x) :
    Allowed t H z s (act u v x y a) := by
  intro i
  rw [act_eq]
  refine Finset.dvd_sum fun j _ => (pow_dvd_pow t (loss_le hs hu H z i.val j.val)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (h j) (coeff_order ht hx _ _ _ _ _ _)

theorem Allowed.leading (h : Allowed t H z s a) (ht : t ≠ 0)
    (hs : 0 < s) (hu : s < 1) (u v y : R) (hx : t ∣ x)
    (i : Fin (n+1)) (hh : ⌊ramp z s i.val⌋ ≤ H)
    (he : ramp z s i.val = (⌊ramp z s i.val⌋:ℚ)) :
    t^(loss H z s i.val+1) ∣ act u v x y a i - a i*(y^i.val*u^(n-i.val)) := by
  rw [act_eq,← Finset.sum_erase_add _ _ (mem_univ i),add_sub_assoc,← mul_sub]
  apply dvd_add
  · refine Finset.dvd_sum fun j hj => ?_
    have hne : j.val ≠ i.val := fun eq => (mem_erase.mp hj).1 (Fin.ext eq)
    refine (pow_dvd_pow t (loss_strict hs hu hne hh he)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul (h j) (coeff_order ht hx _ _ _ _ _ _)
  rw [pow_succ]
  exact mul_dvd_mul (h i) (pair_diagonal _ _ _ hx _ _)
end

end
end EPI.FastChain
