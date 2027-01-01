import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

/-! One exact six-coefficient cubic generates every polynomial relation when the distinct
even/odd pole normal form is independent. This is monic division in Y over R[X]; no
additional affine immersion or smoothness assumption is made or needed. -/
namespace EPI.NativeConormalRatio
noncomputable section
set_option autoImplicit false
open Polynomial
universe u
variable {R S : Type u} [CommRing R] [Nontrivial R] [CommRing S]

theorem actual_native_weierstrass_monic_kernel_of_pole_independence
    (c : R →+* S) (x y : S) (d : Fin 6 → R)
    (hRel : y^2 = c (d 0) + c (d 1)*x + c (d 2)*y + c (d 3)*x^2 +
      c (d 4)*(x*y) + c (d 5)*x^3)
    (hInd : ∀ P Q : Polynomial R,
      P.eval₂ c x + Q.eval₂ c x * y = 0 → P = 0 ∧ Q = 0) :
    let A : Polynomial R := Polynomial.C (d 0) + Polynomial.C (d 1)*Polynomial.X +
      Polynomial.C (d 3)*Polynomial.X^2 + Polynomial.C (d 5)*Polynomial.X^3
    let B : Polynomial R := Polynomial.C (d 2) + Polynomial.C (d 4)*Polynomial.X
    let F : Polynomial (Polynomial R) := Polynomial.X^2 -
      (Polynomial.C B * Polynomial.X + Polynomial.C A)
    let E := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom c x) y
    RingHom.ker E = Ideal.span {F} := by
  intro A B F E
  have hRel' : y^2 = A.eval₂ c x + B.eval₂ c x * y := by
    change y^2 = ((Polynomial.C (d 0) + Polynomial.C (d 1)*Polynomial.X +
      Polynomial.C (d 3)*Polynomial.X^2 + Polynomial.C (d 5)*Polynomial.X^3 : Polynomial R).eval₂ c x) +
      ((Polynomial.C (d 2) + Polynomial.C (d 4)*Polynomial.X : Polynomial R).eval₂ c x) * y
    simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_pow]
    rw [hRel]
    ring
  have hLinear : (Polynomial.C B * Polynomial.X + Polynomial.C A).degree < 2 :=
    Polynomial.degree_linear_lt
  have hMonic : F.Monic := Polynomial.monic_X_pow_sub hLinear
  have hDegree : F.degree = (↑(2 : ℕ) : WithBot ℕ) := by
    have hLt : (Polynomial.C B * Polynomial.X + Polynomial.C A).degree <
        ((Polynomial.X : Polynomial (Polynomial R))^2).degree := by
      rw [Polynomial.degree_X_pow]
      exact hLinear
    change ((Polynomial.X : Polynomial (Polynomial R))^2 -
      (Polynomial.C B * Polynomial.X + Polynomial.C A)).degree = (↑(2 : ℕ) : WithBot ℕ)
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hLt,Polynomial.degree_X_pow]
  have hNat : F.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hDegree
  have hFone : F ≠ 1 := by
    intro h
    rw [h,Polynomial.natDegree_one] at hNat
    omega
  have hF0 : E F = 0 := by
    change (Polynomial.X^2 -
      (Polynomial.C B * Polynomial.X + Polynomial.C A) : Polynomial (Polynomial R)).eval₂
        (Polynomial.eval₂RingHom c x) y = 0
    simp only [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_add,
      Polynomial.eval₂_mul,Polynomial.eval₂_C]
    exact sub_eq_zero.mpr (hRel'.trans (add_comm _ _))
  ext P
  constructor
  · intro hP
    let Q := P %ₘ F
    have hP0 : E P = 0 := RingHom.mem_ker.mp hP
    have hQ0 : E Q = 0 :=
      (Polynomial.eval₂_modByMonic_eq_self_of_root (f := Polynomial.eval₂RingHom c x)
        (p := P) (q := F) (x := y) hF0).trans hP0
    have hQdeg : Q.natDegree ≤ 1 := by
      have hLt := Polynomial.natDegree_modByMonic_lt P hMonic hFone
      change Q.natDegree < F.natDegree at hLt
      omega
    have hQForm : Q = Polynomial.C (Q.coeff 1)*Polynomial.X + Polynomial.C (Q.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hQdeg
    have hQEval : (Q.coeff 0).eval₂ c x + (Q.coeff 1).eval₂ c x * y = 0 := by
      have hE := congrArg E hQForm
      change E Q = E (Polynomial.C (Q.coeff 1)*Polynomial.X + Polynomial.C (Q.coeff 0)) at hE
      rw [hQ0] at hE
      have hEq := hE.symm
      change (Polynomial.C (Q.coeff 1)*Polynomial.X + Polynomial.C (Q.coeff 0)).eval₂
        (Polynomial.eval₂RingHom c x) y = 0 at hEq
      simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X] at hEq
      exact (add_comm _ _).trans hEq
    obtain ⟨h0,h1⟩ := hInd (Q.coeff 0) (Q.coeff 1) hQEval
    have hQzero : Q = 0 := by rw [hQForm,h0,h1,Polynomial.C_0,zero_mul,add_zero]
    exact Ideal.mem_span_singleton.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hMonic).mp hQzero)
  · intro hP
    obtain ⟨Q,hQ⟩ := Ideal.mem_span_singleton.mp hP
    apply RingHom.mem_ker.mpr
    rw [hQ,map_mul,hF0,zero_mul]

end
end EPI.NativeConormalRatio
