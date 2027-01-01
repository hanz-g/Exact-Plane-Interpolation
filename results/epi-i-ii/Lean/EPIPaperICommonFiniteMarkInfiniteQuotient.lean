import EPIPaperICommonFiniteMarkFiveResidues

/-! At the two short nodes geometric summation alone proves that the quotient is not torsion. -/

namespace EPI.Elliptic.FiniteMark
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Mixed Finset
open scoped Classical
variable {D : Coble.Div} {n : ℕ} {σ : Fin 9 → Fin 9}
  {a b c d : Fld} {z : ℝ} {e : ℤ}


section
/-! The ratio of the two short nodes is detected modulo 13^3 after a single power. -/
def quotient := nodeWeight 4 / nodeWeight 5
def initial : R₂₀ := entry 18973917350547394342878 13506799853929167463068
def finalValue : R₂₀ := entry 13239284516261982857056 3088462225336244406260

theorem denom_ne (i : Fin 9) : prodAt modelPoint i ≠ 0 := by
  have u := (opens (RingHom.id FieldOfDefinition)).nonzero
  exact mul_ne_zero (u _) (u _)

theorem first_short : Digit quotient initial := by
  have h : quotient = prodAt modelPoint 5 / prodAt modelPoint 4 := by
    change (2:Fld) / prodAt modelPoint 4 / (2 / prodAt modelPoint 5) = _
    field_simp [denom_ne]
  rw [h]
  exact (local_prod 5).div (local_prod 4) (by decide +kernel)

theorem last_short : Digit (quotient^2184) finalValue := by
  have h : initial^2184 = finalValue := by
    rw [show 2184=2*2*2*3*7*13 from rfl]
    simp only [pow_mul]
    decide +kernel
  rw [← h]
  exact first_short.pow _

def lowerTwo : R₂₀ →+* Quad (ZMod (13*13)) :=
  change (ZMod.castHom (by decide : 13*13 ∣ 13^20) (ZMod (13*13)))

theorem nonidentity : finalValue ≠ 1 := by decide +kernel
theorem reduce_two : lowerTwo finalValue = 1 := by decide +kernel
end

section
/-! Geometric sum descent in the given quadratic ring proves non-torsion without local logarithms. -/
theorem deep_non_torsion {x : O} (h : lowerTwo (high x) = 1) (d : x ≠ 1)
    {n : ℕ} (v : 0 < n) : x^n ≠ 1 := by
  let f := lowerTwo.comp high
  let _ : IsDomain O := Function.Injective.isDomain realize realize_injective
  have aux (a : O) (u : f a = 1) (e : a ≠ 1) {k : ℕ} (t : a^k = 1) : 13*13 ∣ k := by
    have q := geom_sum_mul a k
    rw [t,sub_self] at q
    have y := congrArg f ((mul_eq_zero.mp q).resolve_right (sub_ne_zero.mpr e))
    simp only [map_sum,map_pow,u,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      mul_one,map_zero] at y
    apply (ZMod.natCast_eq_zero_iff k (13*13)).mp
    simpa only [QuadraticAlgebra.re_natCast,QuadraticAlgebra.re_zero] using
      congrArg QuadraticAlgebra.re y
  change f x = 1 at h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w
    have k : 13 ∣ n := dvd_trans (dvd_mul_left 13 13) (aux x h d w)
    obtain ⟨m,rfl⟩ := k
    rw [Nat.mul_comm,pow_mul] at w
    have e := aux (x^m) (by rw [map_pow,h,one_pow]) (ih m (by omega) (by omega)) w
    exact (by decide : ¬ (13:ℕ)*13 ∣ 13) e

theorem quotient_order (n : ℕ) (p : 0 < n) : quotient^n ≠ 1 := by
  obtain ⟨x,f,g⟩ := last_short
  have t : (x:O) ≠ 1 := by
    intro y
    exact nonidentity (g.symm.trans (by rw [y,map_one]))
  intro h
  apply deep_non_torsion (x:=x) (by rw [g,reduce_two]) t p
  apply realize_injective
  rw [map_pow,f,← map_pow,← pow_mul,mul_comm, pow_mul,h,one_pow,map_one,map_one]

theorem quotient_zorder (k : ℤ) (p : k ≠ 0) : quotient^k ≠ 1 := by
  rcases lt_or_gt_of_ne p with n|n
  · rw [show k = -(↑(-k).toNat:ℤ) by omega,zpow_neg,zpow_natCast]
    exact fun e => quotient_order _ (by omega) (inv_eq_one.mp e)
  rw [← Int.toNat_of_nonneg n.le,zpow_natCast]
  exact quotient_order _ (by omega)
end

end
end EPI.Elliptic.FiniteMark
