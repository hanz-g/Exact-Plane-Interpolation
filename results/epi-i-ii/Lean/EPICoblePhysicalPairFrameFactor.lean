import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Scalar chain of the original pair normalization. The ambient old target uses αF=u²g, the
common cubic is C=κ·R/Φ³, and the actual W frame replaces the plane A^d frame by Φ^(-d). This
algebra spells out the exact multiplier that remains to be read from native module frames; it
does not assert those geometric readbacks. -/
namespace EPI.CoblePhysicalPairFrameFactor
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K]

theorem physical_normal_cubic_factor (φ κ R : K) (hφ : φ≠0) :
    φ^6 * (κ*R/φ^3)^2 = κ^2*R^2 := by
  field_simp [hφ]

theorem physical_target_frame_factor (φ κ R : K)
    (hφ : φ≠0) (hκ : κ≠0) (hR : R≠0)
    (d q varpi k : ℕ) (hd : d=varpi+6*q) :
    φ^d * (((φ^6)^q * ((φ^6*(κ*R/φ^3)^2)⁻¹)^k)⁻¹) =
      φ^varpi * κ^(2*k) * R^(2*k) := by
  let x := (φ^6)^q
  let y := (κ^2*R^2)^k
  have hx : x≠0 := pow_ne_zero _ (pow_ne_zero _ hφ)
  have hy : y≠0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ hR))
  have hy' : y=κ^(2*k)*R^(2*k) := by
    dsimp [y]
    rw [mul_pow,←pow_mul,←pow_mul]
  rw [physical_normal_cubic_factor φ κ R hφ,hd,pow_add,pow_mul φ 6 q,inv_pow]
  change φ^varpi*x*(x*y⁻¹)⁻¹ = φ^varpi*κ^(2*k)*R^(2*k)
  calc
    _ = φ^varpi*y := by field_simp [hx,hy]
    _ = _ := by rw [hy',←mul_assoc]

theorem physical_pair_leading_from_frame_chain
    (φ κ R Q' c A : K) (hφ : φ≠0) (hκ : κ≠0) (hR : R≠0) (hQ : Q'≠0)
    (d q varpi t k : ℕ) (hd : d=varpi+6*q) (hk : 2*k≤t)
    (hActual : (φ^d)⁻¹*A =
      c * (((φ^6)^q * ((φ^6*(κ*R/φ^3)^2)⁻¹)^k)⁻¹) * (Q'*R)^(t-2*k)) :
    A/( (Q'*R)^t * φ^varpi) =
      c*κ^(2*k)/(Q'^(2*k)) := by
  have hA : A = φ^d * (c * (((φ^6)^q * ((φ^6*(κ*R/φ^3)^2)⁻¹)^k)⁻¹) * (Q'*R)^(t-2*k)) := by
    calc
      A = φ^d * ((φ^d)⁻¹*A) := by rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero d hφ),one_mul]
      _ = _ := congrArg (φ^d*·) hActual
  have hF := physical_target_frame_factor φ κ R hφ hκ hR d q varpi k hd
  have hA' : A = (c*κ^(2*k))*Q'^(t-2*k)*φ^varpi*R^t := by
    rw [hA]
    calc
      _ = c*(φ^d*(((φ^6)^q * ((φ^6*(κ*R/φ^3)^2)⁻¹)^k)⁻¹))*(Q'*R)^(t-2*k) := by ring
      _ = _ := by
        rw [hF,mul_pow,show R^t=R^(2*k)*R^(t-2*k) by rw [← pow_add]; congr 1; omega]
        ring
  rw [hA',mul_pow,show Q'^t=Q'^(t-2*k)*Q'^(2*k) by rw [←pow_add,Nat.sub_add_cancel hk]]
  field_simp [hφ,hQ,hR]

end
end EPI.CoblePhysicalPairFrameFactor
