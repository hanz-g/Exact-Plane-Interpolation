import EPIEllipticScalarLocalProduct

/-! Under a triangular change of adapted frame the scalar coefficients transform independently with their two line weights. -/
namespace EPI.Elliptic.Scalar
open EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B] {n : ℕ}


theorem pair_diagonal (a w d t c : A) (x : Fin (n+1) → A) (i : Fin (n+1)) :
    a * shift d (w*c) (scale (w*t) x) i =
      (w^(n-i.val) * d^i.val * a) * pair t c x i := by
  unfold pair shift
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < i.val
  · simp [entry,Nat.choose_eq_zero_of_lt h]
  simp only [scale,entry,mul_pow,one_pow]
  rw [show n-i.val = n-j.val+(j.val-i.val) by omega,pow_add]
  ring

theorem pair_change {a w d z t c t' c' : A}
    (k : t' = w*t) (l : d*c'+t'*z = w*c)
    (x : Fin (n+1) → A) (i : Fin (n+1)) :
    pair t' c' (a • shift d z x) i =
      (w^(n-i.val) * d^i.val * a) * pair t c x i := by
  rw [pair_smul,Pi.smul_apply,smul_eq_mul,pair,scale_shift,shift_comp,mul_one,l,k]
  exact pair_diagonal _ _ _ _ _ _ _

end
end EPI.Elliptic.Scalar
