import EPIPaperIRayLocal

/-! Paper I, Proposition 4.4. The failure at the critical locus persists for local injectivity without differentiability. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pair
variable (R : Pair V) {p x : V × ℝ} {u : V} {a t : ℝ}

theorem pair_criterion (h : R.Valid x) :
    (R.SmoothLocal (R.ray x) ↔ R.κ * R.J x.1 R.C - R.k * R.J x.1 R.B ≠ 0) ∧
    (R.OneToOne (R.ray x) ↔ R.κ * R.J x.1 R.C - R.k * R.J x.1 R.B ≠ 0) := by
  have v := R.section_of_valid h
  have b : R.enter (R.ray x) = R.enter x := R.enter_scale x (inv_pos.mpr h.slow)
  have z := R.pencil.normalized (R.enter_mem h) (R.enter_dot h).ne'
  rw [← R.enter_criterion h.toGood]
  have i : R.OneToOne (R.ray x) → R.pencil.J R.pencil.L (R.enter x).1 ≠ 0 := by
    intro j
    apply z.2.mp
    rw [← b]
    exact R.pass_injective v j
  have l : R.pencil.J R.pencil.L (R.enter x).1 ≠ 0 → R.SmoothLocal (R.ray x) := by
    intro d
    apply R.pass_inverse v
    rw [b]
    exact z.1.mpr d
  exact ⟨⟨i ∘ R.injective_of_local,l⟩,⟨i,R.injective_of_local ∘ l⟩⟩

theorem solved (h : R.Valid x) :
    (R.enter x).1 = R.forward x - R.Z - (R.enter x).2 • R.L ∧
    R.pencil.sq (R.enter x).1 = 0 ∧ R.ratio (R.enter x).2 = x.2 := by
  refine ⟨?_,(R.enter_mem h).2.1,R.ratio_rate (R.rate_pos h.ratio).ne'⟩
  rw [← R.enter_eq h.toGood]
  change _ = (R.enter x).1 + (R.Z + (R.enter x).2 • R.L) - R.Z - (R.enter x).2 • R.L
  abel

theorem two_solutions (h : R.Valid x) (r : R.pencil.sq R.L ≠ 0) {q : V × ℝ} :
    q ∈ R.pencil.source ∧ R.pencil.project q = R.forward x ↔
      q = R.enter x ∨ q = R.pencil.reflected (R.enter x) := by
  rw [← R.enter_eq h.toGood]
  exact R.pencil.fibre (R.enter_mem h) r

theorem proposition_four_four (h : R.Valid x) :
    R.forward x ∈ R.pencil.target ∧
    (R.SmoothLocal (R.ray x) ↔ R.κ * R.J x.1 R.C - R.k * R.J x.1 R.B ≠ 0) ∧
    (R.OneToOne (R.ray x) ↔ R.κ * R.J x.1 R.C - R.k * R.J x.1 R.B ≠ 0) ∧
    (R.enter x).1 = R.forward x - R.Z - (R.enter x).2 • R.L ∧
    R.pencil.sq (R.enter x).1 = 0 ∧ R.ratio (R.enter x).2 = x.2 ∧
    (R.pencil.sq R.L ≠ 0 →
      R.pencil.reflected (R.enter x) ∈ R.pencil.source ∧
      R.pencil.project (R.pencil.reflected (R.enter x)) = R.forward x ∧
      (R.pencil.reflected (R.enter x)).1 = (R.enter x).1 -
        (2*R.J (R.enter x).1 R.L / R.pencil.sq R.L) • R.L) := by
  obtain ⟨l,i⟩ := R.pair_criterion h
  obtain ⟨a,b,c⟩ := R.solved h
  refine ⟨R.forward_mem h,l,i,a,b,c,fun r => ?_⟩
  have m := (R.two_solutions h r).mpr (Or.inr rfl)
  exact ⟨m.1,m.2,R.pencil.mirror _⟩

end Pair

end
end EPI.RayPair
