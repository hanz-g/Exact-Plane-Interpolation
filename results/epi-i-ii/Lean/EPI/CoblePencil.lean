import EPI.CobleStep

/-! Exact dimensions along each primitive null ray on the Coble sample. Removing the sextic and twice its adjacent exceptional class gives the uniform two-step recurrence. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

variable [IsAlgClosed K]

theorem Primitive.peel (u : Primitive a) (p : ProjectionBound v)
    (i : Function.Injective v) (n m : ℕ) :
    h0 v ((n+1) • a + (m+1) • canonical) = h0 v (n • a + m • canonical) := by
  have l : pair ((n+1) • a + (m+1) • canonical) (a+canonical) < 0 := by
    rw [pair_add,← natCast_zsmul a (n+1),← natCast_zsmul canonical (m+1),pair_scale,
      pair_scale,add_pair,← norm,← Kdot,u.square,u.orth,commute,← Kdot,u.toNull.shifted_k]
    omega
  rw [(u.prime_pair p i).2.component.fixed i l]
  congr 1
  rw [succ_nsmul,succ_nsmul]
  abel

theorem Primitive.peel_two (u : Primitive a) (p : ProjectionBound v)
    (i : Function.Injective v) (n : ℕ) :
    h0 v ((n+2) • a - J) = h0 v (n • a) := by
  have l : (n+2) • a - J = (n+1+1) • a + (1+1:ℕ) • canonical := by
    rw [marked_J,neg_smul,sub_neg_eq_add]
    rfl
  rw [l,u.peel p i (n+1) 1,u.peel p i n 0,zero_smul,add_zero]

variable [CharZero K]
theorem Primitive.sample_step (u : Primitive a) (e : FieldOfDefinition →+* K) (n : ℕ) :
    h0 (site (point e)) ((n+2) • a) = h0 (site (point e)) (n • a) + 1 := by
  obtain ⟨j,t,p⟩ := marked_equation e
  rw [u.disjoint_J e t p,u.peel_two (sample_bound e) (sites_injective e)]

theorem Primitive.sample_all (u : Primitive a) (e : FieldOfDefinition →+* K) (n : ℕ) :
    h0 (site (point e)) (n • a) = n/2+1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [zero_smul,h0_zero]
    | 1 => rw [one_smul,u.sample_one e]
    | n+2 => rw [u.sample_step e,ih n (by omega)];omega

theorem Primitive.sample_pencil (u : Primitive a) (e : FieldOfDefinition →+* K) :
    h0 (site (point e)) (a+a) = 2 := by
  simpa only [two_smul] using (show h0 (site (point e)) ((2:ℕ) • a) = 2 from u.sample_all e 2)

end
end EPI.Incidence.Coble
