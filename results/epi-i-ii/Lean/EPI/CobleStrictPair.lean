import EPI.CobleJoint

/-! Additivity of strictly future projections on the joint generic fiber. In particular every effective divisor on a primitive null ray is integral if its projection is primitive. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

theorem strict_of_components (h : ∀ ⦃b⦄, Component v b → Future (projection b)) :
    StrictBound v := by
  intro a s w
  have t : a = 0 ∨ Future (projection a) := by
    refine s.induction (P:=fun c => c = 0 ∨ Future (projection c)) (Or.inl rfl)
      (fun c k => Or.inr (h k)) ?_
    intro x y j l
    rcases j with rfl|j
    · rwa [zero_add]
    rcases l with rfl|l
    · exact Or.inr (by rwa [add_zero])
    exact Or.inr (by rw [project_add];exact j.add l)
  exact t.resolve_left w

theorem joint_strict (s : ProjectionBound v) (i : Function.Injective v)
    (x : Actual v a f) (y : Actual v b g) (h : Prime f) (p : Prime g)
    (t : 0 < Kdot a) (q : 0 < Kdot b) (d : a ≠ b) : StrictBound v :=
  strict_of_components (fun _ c => joint_prime s i x y h p t q d c)

theorem StrictBound.toBound (h : StrictBound v) : ProjectionBound v := by
  intro a s
  by_cases e : a = 0
  · rw [e]; exact Admissible.zero
  exact Or.inr (h s e)

theorem Component.nonzero (h : Component v a) : a ≠ 0 := by
  intro e
  cases h with
  | atInfinity => exact (by decide : plane ≠ 0) e
  | exceptional i =>
    have j := exceptional_k i
    simp [e,Kdot,pair] at j
  | curve u h =>
    have d := u.degree
    rw [e] at d
    have l := positive_degree u.nz h.not_isUnit
    change (_:ℤ) = 0 at d
    omega

theorem StrictBound.component (h : StrictBound v) (s : Component v a) :
    Future (projection a) := h s.effective s.nonzero

end
end EPI.Incidence.Coble
