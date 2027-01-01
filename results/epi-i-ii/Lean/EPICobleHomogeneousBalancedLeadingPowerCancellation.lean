import EPICobleHomogeneousLeadingPowerCancellation

/-! Balanced leading extraction for signed ruling exponent:
the cleared equation has determinant powers [u]₊ and [−u]₊ on the
two sides, with t+[u]₊=2h+[−u]₊.  This is the extra case not covered
by the original natural-only leading theorem. -/
noncomputable section
namespace EPI.CobleHomogeneousLeadingPowerCancellation
open scoped BigOperators
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private theorem homogeneous_scale_sum (h : ℕ) (w a b : R) (c : Fin (h+1) → R) :
    (∑ i : Fin (h+1), c i*(w^2*a)^(h-i.val)*(w^2*b)^i.val) =
      w^(2*h)*(∑ i : Fin (h+1), c i*a^(h-i.val)*b^i.val) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  calc
    _ = (w^(2*(h-i.val))*w^(2*i.val))*(c i*a^(h-i.val)*b^i.val) := by ring
    _ = _ := by
      rw [← pow_add]
      have hi : i.val ≤ h := Nat.lt_succ_iff.mp i.isLt
      rw [show 2*(h-i.val)+2*i.val=2*h by omega]

theorem homogeneous_balanced_power_cancellation (h t n m : ℕ) (ht : t+n=2*h+m)
    (w d a b f D S₀ S₁ F : R) (hw : w ≠ 0)
    (c : Fin (h+1) → R)
    (hD : D=w*d) (h₀ : S₀=w^2*a) (h₁ : S₁=w^2*b) (hF : F=w^t*f)
    (hEq : D^n*F = D^m*(∑ i : Fin (h+1), c i*S₀^(h-i.val)*S₁^i.val)) :
    d^n*f = d^m*(∑ i : Fin (h+1), c i*a^(h-i.val)*b^i.val) := by
  have hL : D^n*F = w^(t+n)*(d^n*f) := by
    rw [hD,hF,mul_pow,pow_add]
    ring
  have hR : D^m*(∑ i : Fin (h+1), c i*S₀^(h-i.val)*S₁^i.val) =
      w^(2*h+m)*(d^m*(∑ i : Fin (h+1), c i*a^(h-i.val)*b^i.val)) := by
    rw [hD,h₀,h₁,homogeneous_scale_sum,mul_pow,pow_add]
    ring
  rw [hL,hR,ht] at hEq
  exact mul_left_cancel₀ (pow_ne_zero _ hw) hEq

theorem homogeneous_balanced_leading_powerSeries (h t n m : ℕ) (ht : t+n=2*h+m)
    (d a b : R) (D S₀ S₁ F rD r₀ r₁ : PowerSeries R)
    (c : Fin (h+1) → PowerSeries R)
    (hD : D=PowerSeries.X*PowerSeries.C d+PowerSeries.X^2*rD)
    (h₀ : S₀=PowerSeries.X^2*PowerSeries.C a+PowerSeries.X^3*r₀)
    (h₁ : S₁=PowerSeries.X^2*PowerSeries.C b+PowerSeries.X^3*r₁)
    (hF : (PowerSeries.X : PowerSeries R)^t ∣ F)
    (hEq : D^n*F = D^m*(∑ i : Fin (h+1), c i*S₀^(h-i.val)*S₁^i.val)) :
    d^n*PowerSeries.coeff t F =
      d^m*(∑ i : Fin (h+1), PowerSeries.constantCoeff (c i)*a^(h-i.val)*b^i.val) := by
  obtain ⟨f,hf⟩ := hF
  let w : PowerSeries R := PowerSeries.X
  let d' := PowerSeries.C d+w*rD
  let a' := PowerSeries.C a+w*r₀
  let b' := PowerSeries.C b+w*r₁
  have hD' : D=w*d' := by rw [hD]; dsimp only [d',w]; ring
  have h₀' : S₀=w^2*a' := by rw [h₀]; dsimp only [a',w]; ring
  have h₁' : S₁=w^2*b' := by rw [h₁]; dsimp only [b',w]; ring
  have hh := homogeneous_balanced_power_cancellation h t n m ht w d' a' b' f D S₀ S₁ F
    PowerSeries.X_ne_zero c hD' h₀' h₁' hf hEq
  have hRes := congrArg (PowerSeries.constantCoeff (R := R)) hh
  simp only [map_mul,map_pow,map_sum,d',a',b',w,map_add,PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X,zero_mul,add_zero] at hRes
  have hCf : PowerSeries.coeff t F = PowerSeries.constantCoeff f := by
    rw [hf,PowerSeries.coeff_X_pow_mul',ite_eq_left (le_refl t),Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hCf]
  exact hRes

end EPI.CobleHomogeneousLeadingPowerCancellation
