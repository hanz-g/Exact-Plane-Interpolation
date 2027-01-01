import EPI.PlaneProduct
import EPI.GenericOrder
import EPI.Strip
import Mathlib.Data.Nat.Sqrt

/-! I, §9. A quantitative cofinal version of the equal-ray argument.
Just one empty test with m ≥ S² excludes every subcritical
mixed system with total weight at most S. No asymptotic expansion,
vanishing theorem, or finite interpolation table is needed. -/
namespace EPI.Ten.Nagata
open EPI.PolynomialJet EPIOneMarkedRees BiranII Module EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {n : Fin 10 → ℕ} {d m r S : ℕ}

def lastBelow (m : ℕ) := Nat.sqrt (10*m^2-1)

theorem below_iff (hm : 0 < m) : d ≤ lastBelow m ↔ d^2 < 10*m^2 := by
  rw [lastBelow,Nat.le_sqrt,← pow_two]
  have : 0 < 10*m^2 := by positivity
  omega

theorem chi_below (h : d^2 < 10*m^2) : (Sextic.χ d m).toNat = 0 := by
  have k : 3*d < 10*m := by
    by_contra! t
    nlinarith [Nat.pow_le_pow_left t 2]
  have e : (d+1)*(d+2) ≤ 10*m*(m+1) := by nlinarith
  have z : ((d:ℤ)+1)*(d+2) ≤ 10*m*(m+1) := by exact_mod_cast e
  unfold Sextic.χ
  omega

theorem positive_higher (h : 0 < genericDim n (d+1)) (l : d ≤ r) :
    0 < genericDim n (r+1) := by
  obtain ⟨p,_,u⟩ := minimum_exists ℚ n (r+1)
  rw [← u,PlaneProduct.pos_iff]
  obtain ⟨f,hf,t⟩ := PlaneProduct.pos_iff.mp (h.trans_le (genericDim_le _ p _))
  have b := (mem_system _ _ _ _).mp hf
  exact ⟨f,(mem_system _ _ _ _).mpr ⟨b.1.trans l,b.2⟩,t⟩

theorem power (h : 0 < genericDim n (d+1)) (k : ℕ) :
    0 < genericDim (fun j => k * n j) (k*d+1) := by
  have H := PlaneProduct.generic_product (fun _ : Fin k => n) (fun _ => d) (fun _ => h)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using H

/-- A uniformly effective system within 3/2 of the ray.
Use the smallest integer strictly greater than √10 r + 1/2. -/
def fill (r : ℕ) := (Nat.sqrt (40*r^2)+3)/2

theorem fill_effective (r : ℕ) :
    0 < genericDim (fun _ : Fin 10 => r) (fill r + 1) := by
  let u := Nat.sqrt (40*r^2)
  let e := fill r
  have h : 40*r^2 < (u+1)^2 := by rw [pow_two (u+1)]; exact Nat.lt_succ_sqrt _
  have w : u+1+1 ≤ 2*e := by unfold e fill u; omega
  have j : 6*r < u+1 := by
    by_contra! z
    nlinarith [Nat.pow_le_pow_left z 2]
  have q : 3*r < e := by omega
  have v := Nat.pow_le_pow_left w 2
  have f : 10*tri r < tri (e+1) := by
    nlinarith only [h,v,q,j,tri_double r,tri_double (e+1)]
  refine lt_of_lt_of_le ?_ (expected_le _ _)
  simp only [jetLength,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.sub_pos_of_lt f

theorem square_add {a b x y : ℕ} (h : a^2 < 40*x^2) (k : b^2 ≤ 40*y^2) :
    (a+b)^2 < 40*(x+y)^2 := by
  have e : a*b ≤ 40*x*y := by
    by_contra! t
    nlinarith only [Nat.mul_le_mul h.le k,Nat.pow_lt_pow_left t (by decide : (2:ℕ) ≠ 0)]
  nlinarith only [h,k,e]

/-- Multiples of one effective system, completed to the requested order
by a uniformly effective remainder. -/
theorem fill_gap {t : ℕ} (b : (2*t*d+3)^2 < 40*(t*S)^2) (r : ℕ) :
    (t*d+fill r)^2 < 10*(t*S+r)^2 := by
  have c := square_add b (show Nat.sqrt (40*r^2) ^ 2 ≤ 40*r^2 by
    rw [pow_two]; exact Nat.sqrt_le _)
  have w : 2*(t*d+fill r) ≤ 2*t*d+3+Nat.sqrt (40*r^2) := by
    unfold fill
    rw [Nat.mul_add,← Nat.mul_assoc]
    omega
  nlinarith only [Nat.pow_le_pow_left w 2,c]

def EmptyTest (m : ℕ) : Prop := genericDim (fun _ : Fin 10 => m) (lastBelow m + 1) = 0

theorem add_equal {a b : ℕ} (u : 0 < genericDim (fun _ : Fin 10 => a) (d+1))
    (v : 0 < genericDim (fun _ : Fin 10 => b) (r+1)) :
    0 < genericDim (fun _ : Fin 10 => a+b) (d+r+1) := by
  have g := PlaneProduct.generic_product
    (fun i : Fin 2 => fun _ : Fin 10 => if i=0 then a else b)
    (fun i => if i=0 then d else r) (by
      intro i
      split <;> first | exact u | exact v)
  simpa [Fin.sum_univ_two] using g

theorem test_equal (t : EmptyTest m)
    (b : (2*(m/S)*d+3)^2 < 40*(m/S*S)^2) :
    genericDim (fun _ : Fin 10 => S) (d+1) = 0 := by
  by_contra! j
  have k := fill_gap b (m%S)
  have q := add_equal (a:=m/S*S) (power (n:=fun _ : Fin 10 => S)
    (Nat.pos_of_ne_zero j) (m/S)) (fill_effective (m%S))
  rw [Nat.div_add_mod'] at k q
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro a; simp [a] at b)
  exact (Nat.ne_of_gt (positive_higher q ((below_iff hm).mpr k))) t

theorem test_with_gap (t : EmptyTest m)
    (gap : 3*d < (m/(∑ i, n i))*((∑ i, n i)^2-10*d^2)) :
    genericDim n (d+1) = 0 := by
  by_contra! e
  let s := ∑ i, n i
  have w := PlaneProduct.symmetrize (Nat.pos_of_ne_zero e)
  rw [Fintype.card_fin] at w
  have l : 0 < m/s := Nat.pos_of_ne_zero (by
    intro z
    change 3*d < m/s*(s^2-10*d^2) at gap
    simp [z] at gap)
  apply (Nat.ne_of_gt w)
  apply test_equal t
  rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt] at gap
  unfold s at l
  nlinarith only [Nat.mul_le_mul_left (m/(∑ i, n i)) gap,l]

theorem one_test (t : EmptyTest m) (size : (∑ i, n i)^2 ≤ m)
    (gap : 10*d^2 < (∑ i, n i)^2) : genericDim n (d+1) = 0 := by
  apply test_with_gap t
  let s := ∑ i, n i
  have z : 3*d < s := by unfold s; by_contra! k; nlinarith [Nat.pow_le_pow_left k 2]
  have l : s ≤ m/s := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by rw [← pow_two]; exact size)
  exact (z.trans_le l).trans_le (Nat.le_mul_of_pos_right _ (by omega))

def Cofinal : Prop := ∀ M : ℕ, ∃ m ≥ M, EmptyTest m

def Mixed : Prop := ∀ (n : Fin 10 → ℕ) (d : ℕ),
  10*d^2 < (∑ i, n i)^2 → genericDim n (d+1) = 0

theorem cofinal_iff : Cofinal ↔ Mixed := by
  constructor
  · intro h n d e
    obtain ⟨m,l,t⟩ := h ((∑ i, n i)^2)
    exact one_test t l e
  intro h M
  refine ⟨M+1,by omega,h (fun _ => M+1) (lastBelow (M+1)) ?_⟩
  have k := (@below_iff (lastBelow (M+1)) (M+1) (by omega)).mp le_rfl
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  nlinarith

end
end EPI.Ten.Nagata
