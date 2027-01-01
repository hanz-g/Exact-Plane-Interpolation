import EPIEllipticTateLineScalarSequences
import EPIEllipticTateLineScalarTransfer

/-! The two base coordinates at the mark have the even and odd Gaussian expansions, with no undetermined factor. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries

open Homogeneous
variable {n N : ℕ} {l r L R δ : PowerSeries K}
  {v : Fin (n+1) → Kˣ → K} {T : Fin (n+1) → PowerSeries K}
  {J : Disc (sq_lt hq) p}

variable {s : ℕ → ℤ} {x y : PowerSeries (PowerSeries K)}

variable [CharZero K] {m : ℤ}
variable {A W : Fin (n+1) → ℤ → K}

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] in
theorem square_block (q : Kˣ) (k j : ℤ) :
    (single (q^2) (q^k)).val j = (q:K)^(j*(j-1)+k*j) := by
  have e : 2*(j*(j-1)/2) = j*(j-1) := by
    have : Even (j*(j-1)) := by
      rcases Int.even_or_odd j with a|a
      · exact a.mul_right _
      · exact Even.mul_left (show Even (j-1) from by obtain ⟨u,r⟩ := a; exact ⟨u,by omega⟩) _
    rw [Int.even_iff] at this
    omega
  change tateThetaCoeff (q^2) j * ((-(q^k) : Kˣ):K)^j = _
  rw [tateThetaCoeff,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_zpow_eq_zpow_val,
    show -((q:K)^k) = -1 * (q:K)^k by rw [neg_one_mul],
    mul_zpow,← zpow_natCast (q:K) 2,← zpow_mul,← zpow_mul,show ((2:ℕ):ℤ) = 2 by rfl,
    e,mul_mul_mul_comm,← mul_zpow,neg_one_mul,neg_neg,one_zpow,one_mul,← zpow_add₀ q.ne_zero]

omit [IsUltrametricDist K] [CharZero K] in
theorem block_sums (hq : ‖(q : K)‖ < 1) (p : Kˣ) :
    HasSum (fun j : ℤ => (q:K)^(j*(j-1)) * (p:K)^j) (left q 1 p) ∧
    HasSum (fun j : ℤ => (q:K)^(j*j) * (p:K)^j) (right q 1 p) := by
  have u (k : ℤ) := series (sq_lt hq) (by decide) (single (q^2) (q^k)) p
  have l := u 0
  have r := u 1
  simp only [square_block,Units.val_zpow_eq_zpow_val,zero_mul,add_zero] at l
  simp only [square_block,Units.val_zpow_eq_zpow_val,one_mul,show ∀ j : ℤ, j*(j-1)+j=j*j by
    intro j;ring] at r
  rw [value_single,zpow_zero,neg_one_mul,← left_unit] at l
  rw [value_single,zpow_one,neg_mul,← mul_neg,← right_unit] at r
  exact ⟨l,r⟩

omit [IsUltrametricDist K] [CharZero K] in
theorem Centre.origin (hq : ‖(q : K)‖ < 1) (e : Centre q p x y) : origin q p x y := by
  obtain ⟨l,r,hl,hr,h⟩ := e
  have b := block_sums hq p
  rw [hl.unique b.1,hr.unique b.2] at h
  exact h

end
end EPI.Elliptic.TateLine
