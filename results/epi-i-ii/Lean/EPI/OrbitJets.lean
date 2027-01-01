import EPI.OrbitRank

/-! Diagonal scaling of the actual marked jet matrix. The row multiplier
uses the derivative exponents, so no division or nonvanishing assumption
on a point coordinate is needed. -/
namespace EPI.Orbit
open Matrix Module BiranII EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K] {l d : ℕ}

def weight (q : ℕ) (u : Column d) : ℕ := u.2.val + q * u.2.rev.val

def sites (q : ℕ) (p : ι → K × K) (z : Fin l → K) (a : Fin l × ι) : K × K :=
  (z a.1 * (p a.2).1,z a.1 ^ q * (p a.2).2)

def mult (l : ℕ) (n : ι → ℕ) (a : Fin l × ι) : ℕ := n a.2

abbrev actual (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :=
  (universalMatrix ℤ n d).map (specialize p)

theorem scaled_digit (x a : K) (m j : ℕ) :
    x^j * digit (x*a) m j = x^m * digit a m j := by
  by_cases h : j ≤ m
  · rw [digit,digit,mul_pow]
    calc
      _ = x^(j + (m-j)) * (a^(m-j) * (m.choose j : K)) := by rw [pow_add];ring
      _ = _ := by rw [Nat.add_sub_of_le h]
  · simp [digit,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

def row (n : ι → ℕ) (j : Fin l) (i : Row n) : Row (mult l n) :=
  ⟨(j,i.1),i.2⟩

theorem scale_entry (q : ℕ) (n : ι → ℕ) (p : ι → K × K) (z : Fin l → K)
    (j : Fin l) (i : Row n) (u : Column d) :
    z j ^ weight q i.2 * actual (mult l n) (sites q p z) d (row n j i) u =
      z j ^ weight q u * actual n p d i u := by
  simp only [actual,specialize_matrix,universalMatrix_eval_entry,deltaJet,row,sites,weight,
    pow_add,pow_mul]
  rw [mul_mul_mul_comm (z j ^ i.2.2.val),scaled_digit,scaled_digit,mul_mul_mul_comm]

theorem scaled_rank [Fintype ι] (q : ℕ) (n : ι → ℕ) (p : ι → K × K)
    (d : ℕ) (z : Fin l → K) (hz : Function.Injective z) (hp : ∀ j, z j ^ l = 1)
    (b : Fin l → ℕ)
    (hb : ∀ k, Block (actual n p d) (weight q) l k.val (b k)) :
    ∑ k, b k ≤ finrank K (LinearMap.range (atSites (mult l n) (sites q p z) d)) := by
  rw [← rank_specialize]
  exact assemble _ _ (weight q) z hz hp (row n)
    (fun j i => z j ^ weight q i.2) (scale_entry q n p z) b hb

theorem scaled_exact [Fintype ι] (q : ℕ) (n : ι → ℕ) (p : ι → K × K)
    (d : ℕ) (z : Fin l → K) (hz : Function.Injective z) (hp : ∀ j, z j ^ l = 1)
    (b : Fin l → ℕ)
    (hb : ∀ k, Block (actual n p d) (weight q) l k.val (b k))
    (hs : min (tri d) (jetLength (mult l n)) ≤ ∑ k, b k) :
    planeExact (mult l n) (sites q p z) d := by
  rw [planeExact_iff_rank,rank_specialize]
  exact hs.trans (scaled_rank q n p d z hz hp b hb)

end
end EPI.Orbit
