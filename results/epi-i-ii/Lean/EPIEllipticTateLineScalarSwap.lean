import EPIEllipticTateLineScalarNumerator

/-! The one-step multiplier of each scalar cancels the power of the marked point in its accompanying column. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

variable {n : ℕ} {x : ℤ} {r : Kˣ} {B : Fin (n+1) → Kˣ → K}

open Homogeneous
variable {N : ℕ} {v : Fin (n+1) → Kˣ → K}


def ev (z : Kˣ) : (Kˣ → K) →+* K where
  toFun f := f z
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

omit [IsUltrametricDist K] in
theorem Inputs.step (h : Inputs hq p a N v) (i : Fin (n+1)) (z : Kˣ) :
    v i (q*z) * (p:K)^i.val = ↑(a*z^(-(N:ℤ))) * v i z := by
  rw [(h i).shift z,mul_right_comm,← Units.val_pow_eq_pow_val,← Units.val_mul,
    mul_inv,inv_inv,mul_right_comm _ _ (p^i.val),mul_assoc a,inv_mul_cancel,mul_one]

omit [IsUltrametricDist K] in
theorem Inputs.swap (h : Inputs hq p a N v) (i : Fin (n+1)) (z : Kˣ) :
    TateLine.numerator q p v i (q*z) =
      ↑(a*z^(-(N:ℤ)-(i.val:ℤ))) * TateLine.numerator q p v i.rev z := by
  have s : ev (q*z) (-left q 1) = ev z (-right q 1) := by
    change -left q 1 (q*z) = -right q 1 z
    rw [left_step,Units.val_one,one_mul]
  have t : ev (q*z) (-right q 1) = ↑(z⁻¹) * ev z (-left q 1) := by
    change -right q 1 (q*z) = ↑(z⁻¹) * -left q 1 z
    rw [right_step,one_mul,mul_neg]
  have w : ev (q*z) (right q p) = ↑p * ↑(z⁻¹) * ev z (left q p) := by
    rw [← Units.val_mul]
    exact right_step q p z
  have k := pencil_swap (ev z) (ev (q*z)) v (left q p) (right q p)
    (-left q 1) (-right q 1) (↑(a*z^(-(N:ℤ))):K) p (↑(z⁻¹):K)
    (left_step q p z) w s t (fun j => h.step j z) i
  change TateLine.numerator q p v i (q*z) = ↑(a*z^(-(N:ℤ))) *
    (TateLine.numerator q p v i.rev z * (↑(z⁻¹):K)^i.val) at k
  rw [k,sub_eq_add_neg,zpow_add,zpow_neg z (i.val:ℤ),zpow_natCast z i.val,← inv_pow,
    ← mul_assoc a,Units.val_mul _ ((z⁻¹)^i.val),Units.val_pow_eq_pow_val]
  ring

end
end EPI.Elliptic.TateLine
