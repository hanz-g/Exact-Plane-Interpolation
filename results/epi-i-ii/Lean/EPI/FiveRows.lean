import EPI.FiveLift

/-! Rotation of a matching row contributes the frame factor ρ^(2w).
We keep all exponents of z nonnegative and allow a signed order u. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
def invAnchor (i : Fin 2) (s : Bool) : ℕ :=
  if i = 0 then (if s then 524 else 297) else (if s then 451 else 865)

def atDen (i : Fin 2) (s : Bool) : ℕ :=
  if i = 0 then (if s then 329 else 143) else (if s then 901 else 710)

theorem anchors : (∀ i s, (invAnchor i s : F) = (anchor i s : F)⁻¹) ∧
    (∀ i s, (atDen i s : F) = (invDen i s : F)⁻¹) ∧ (∀ g, roots g ≠ 0) :=
  by decide +kernel

def pre (u : ℤ) (w : ℕ) (i : Fin 2) (s : Bool) : ℕ :=
  invDen i s ^ u.toNat * atDen i s ^ (-u).toNat * invAnchor i s ^ (2*w) % 1021

abbrev red := reduce ∘ point

theorem den_base (g i s) : den red (g,i,s) = (atDen i s : F) := by
  rw [den,red,reduced_product,Function.comp_apply,reduce_point,anchors.2.1,
    (factors g i s).2,inv_inv]

theorem pre_eq (u : ℤ) (w : ℕ) (g i s) :
    roots g ^ (2*w) * prefactor red (phi red) u w (g,i,s) = (pre u w i s : F) := by
  rw [pre,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_pow,anchors.1,← map_integral reduce,Function.comp_apply,integral,map_mul,
    map_mul,map_pow,map_pow,map_pow,map_invO reduce (den_nz _),
    map_invO reduce (point_nonzero _),map_den,den_base,reduce_point,atBranch,
    anchors.2.1,inv_inv,mul_inv,mul_pow,inv_pow (roots g)]
  have hn : roots g ^ (2*w) ≠ 0 := pow_ne_zero _ (anchors.2.2 g)
  linear_combination (invDen i s : F)^u.toNat * ((invDen i s : F)⁻¹)^(-u).toNat *
    ((anchor i s : F)⁻¹)^(2*w) * mul_inv_cancel₀ hn

def fac (u : ℤ) (w : ℕ) (i : Fin 2) (s : Bool) (v k : ℕ) : F :=
  (anchor i s : F)^v * (multiplier i s : F)^k * (pre u w i s : F)

theorem factor_eq (u : ℤ) (w : ℕ) (g i s v k) :
    roots g ^ (2*w) * factor red (prefactor red (phi red) u w) (scale red) (g,i,s) v k =
      roots g^v * fac u w i s v k := by
  rw [factor,mul_left_comm,pre_eq,fac,show scale red (g,i,s) = _ from reduced_scale _,
    ← (factors g i s).1,red,Function.comp_apply,reduce_point,atBranch,mul_pow]
  ring

def testEntry (H : ℕ) (u : ℤ) (w i j : ℕ) : Test → F
  | .opposite a s r l => jet (anchor a s) i j r l
  | .matchAt a k => (signed H i).coeff k *
    (fac u w a false (i+2*j) k - fac u w a true (i+2*j) k)

def shiftWeight (w : ℕ) : Test → ℕ
  | .opposite _ _ r l => 2*r+l
  | .matchAt _ _ => 2*w

theorem row_eq (H : ℕ) (u : ℤ) (w i j : ℕ) (g) (e : Test) :
    roots g ^ shiftWeight w e * Rect.row red (prefactor red (phi red) u w) (scale red)
      H g i j e = roots g ^ (i+2*j) * testEntry H u w i j e := by
  cases e with
  | opposite a s r l =>
    rw [Rect.row,red,Function.comp_apply,reduce_point]
    exact jet_scale _ _ _ _ _ _
  | matchAt a k =>
    rw [shiftWeight,Rect.row,mul_left_comm,mul_sub,factor_eq,factor_eq,testEntry,
      ← mul_sub,mul_left_comm]
    rfl

end
end EPI.Roster.Five
