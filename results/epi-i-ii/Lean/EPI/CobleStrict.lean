import EPI.CobleFamily

/-! The boundary case of zero projection disappears entirely at a very general marking. Vanishing tests for all signed effective classes. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open BiranII Module EPIShared.ActualAtSitesMatrix EPIShared.MarkedRankOpen
variable {L : Type*} [Field L] {y : Ten → L × L}

def StrictBound (v : Ten → K × K) :=
  ∀ ⦃a⦄, Effective v a → a ≠ 0 → Future (projection a)

theorem very_general_strict (h : EPI.Ten.VeryGeneral y) : StrictBound y := by
  intro a t u
  rcases very_general_bound h t with ⟨n,rfl⟩|g
  · have l : 0 < n := by
      by_contra! z
      rw [Nat.eq_zero_of_le_zero z,zero_smul] at u
      contradiction
    have p : ordersOf (n • J) = fun _ => 2*n := by
      ext i
      simp [ordersOf,J,mul_comm]; omega
    have q : (n • J).1.toNat = 6*n := by simp [J,mul_comm]; omega
    have b := (effective_iff.mp t).2
    rw [p,q] at b
    have e : (∑ _i : Ten, 2*n) = 10*(2*n) := by simp [Ten]
    have d := h.lower_mixed (d:=6*n) (n:=fun _ => 2*n) (by rw [e];omega) (by rw [e];omega)
    exact ((not_lt_of_ge d.1.le) b).elim
  exact g

theorem ProjectionBound.squared (p : ProjectionBound v) (s : Effective v a) :
    0 ≤ norm a + (Kdot a)^2 := by
  rw [← projected_square]
  rcases (p s).cone with g|g
  · simp [g,norm,pair]
  exact g.2

theorem ProjectionBound.negative (p : ProjectionBound v) (d : 0 ≤ a.1)
    (h : norm a + (Kdot a)^2 < 0) :
    planeDim (ordersOf a) v (a.1.toNat+1) = 0 := by
  by_contra z
  exact not_lt_of_ge (p.squared (effective_iff.mpr ⟨d,Nat.pos_of_ne_zero z⟩)) h

theorem StrictBound.positive (p : StrictBound v) (s : Effective v a) (e : a ≠ 0) :
    3*Kdot a < a.1 :=
  sub_pos.mp ((projection_degree a) ▸ (p s e).1)

end
end EPI.Incidence.Coble
