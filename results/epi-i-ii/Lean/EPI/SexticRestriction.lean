import EPI.SexticColumns

/-! Separate the standard monomials on the parametrized sextic,
using the two extremal powers after undoing translation. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {d : ℕ} {K : Type*} [Field K]

def mono {S : Type*} [CommRing S] (a : BasisIndex d) (w x y : S) :=
  w ^ iw a * x ^ ix a * y ^ iy a

theorem mono_map {S L : Type*} [CommRing S] [CommRing L] (f : S →+* L)
    (a : BasisIndex d) (w x y : S) :
    f (mono a w x y) = mono a (f w) (f x) (f y) := by
  simp only [mono,map_mul,map_pow]

theorem mono_scale {S : Type*} [CommRing S] (a : BasisIndex d) (r w x y : S) :
    mono a (r*w) (r*x) (r*y) = r^(iw a + ix a + iy a) * mono a w x y := by
  simp only [mono,mul_pow,pow_add]
  ring

def tr (c : K) (a : BasisIndex d) := mono a (W (T c)) (Ux (T c)) (Uy (T c))

def bare (K : Type*) [Field K] (a : BasisIndex d) := mono a (W (X : K[X])) (Ux X) (Uy X)

theorem translate_tr (c : K) (a : BasisIndex d) : taylor c (tr c a) = bare K a := by
  simp only [tr,bare,mono,W,Ux,Uy,T,taylor_apply,mul_comp,
    add_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,one_comp,ofNat_comp,Nat.cast_ofNat]

theorem bare_initial (a : BasisIndex d) : Initial (low a) 1 (bare K a) := by
  have h : Initial 1 (1 : K) (Ux X) := by
    refine Initial.of_quotient (f := X^5 + 1) ?_ ?_
    · unfold Ux
      ring
    simp
  have u : Initial 0 (1 : K) (Uy X) := Initial.at_zero (by simp [Uy])
  have g : Initial 2 (1 : K) (W X) := Initial.boundary
  simpa only [low,bare,mono,one_mul,one_pow,zero_mul,add_zero] using
    ((g.pow (iw a)).mul (h.pow (ix a))).mul (u.pow (iy a))

variable [CharZero K]

theorem bare_degree (a : BasisIndex d) :
    (bare K a).natDegree = high a ∧ bare K a ≠ 0 := by
  have hx : (Ux (X : K[X])).natDegree = 6 := by
    rw [Ux,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X,natDegree_X_pow];decide),
      natDegree_X_pow]
  have hy : (Uy (X : K[X])).natDegree = 5 := by
    have e : (89 * X^5 : K[X]).natDegree = 5 := by
      rw [← map_ofNat (C : K →+* K[X]) 89,natDegree_C_mul (by norm_num),natDegree_X_pow]
    rw [Uy,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one,e];decide),e]
  have hw : W (X : K[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
  have x : Ux (X : K[X]) ≠ 0 := fun e => by rw [e,natDegree_zero] at hx;contradiction
  have y : Uy (X : K[X]) ≠ 0 := fun e => by rw [e,natDegree_zero] at hy;contradiction
  have z := mul_ne_zero (pow_ne_zero (iw a) hw) (pow_ne_zero (ix a) x)
  refine ⟨?_,mul_ne_zero z (pow_ne_zero _ y)⟩
  rw [bare,mono,natDegree_mul z (pow_ne_zero _ y),natDegree_mul (pow_ne_zero _ hw)
    (pow_ne_zero _ x),natDegree_pow,natDegree_pow,natDegree_pow,hx,hy,W,natDegree_X_pow,high]
  omega

theorem tr_bound (c : K) (a : BasisIndex d) :
    (tr c a).natDegree + 36 * power a ≤ 6*d := by
  rw [← natDegree_taylor _ c,translate_tr,(bare_degree _).1,high]
  have e := weight a
  omega

def pivot (a : BasisIndex d) := if iy a < 4 then high a else low a

theorem pivot_ne (a : BasisIndex d) : (bare K a).coeff (pivot a) ≠ 0 := by
  rw [pivot]
  split
  · rw [← (bare_degree (K := K) a).1,← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (bare_degree a).2
  rw [(bare_initial a).coeff]
  exact one_ne_zero

theorem pivot_other {a b : BasisIndex d} (p : power a = power b)
    (s : score b ≤ score a) (ne : b ≠ a) : (bare K b).coeff (pivot a) = 0 := by
  rw [pivot]
  split
  · rename_i hy
    exact coeff_eq_zero_of_natDegree_lt ((bare_degree b).1.trans_lt (high_separates hy p s ne))
  rename_i hy
  exact ((bare_initial b).drop (low_separates hy p s ne)).coeff

end
end EPI.Roster.Direct
