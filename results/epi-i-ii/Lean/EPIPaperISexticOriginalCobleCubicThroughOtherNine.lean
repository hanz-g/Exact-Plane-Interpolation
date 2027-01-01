import EPIPaperISexticOriginalVeroneseGradedCodimension
import EPIPaperISexticOriginalCobleActualEulerCoframeFieldScale

/-! The cubic is chosen by nine evaluations at the actual labelled
nodes. Its homogeneous restriction to the same literal sextic
parametrization cannot vanish identically, because the verified
homogeneous kernel starts at degree six. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev left (i : ActualE0PairIndex) := EPI.Roster.embed K (EPI.Roster.model.left i)
private theorem leftUnit (i : ActualE0PairIndex) : IsUnit (left K i) :=
  EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i

def originalCobleCubicAtNode (i : ActualE0PairIndex) : SexticPlanePoly K →ₐ[K] K :=
  MvPolynomial.aeval (fun j => paramAtA (RingHom.id K) (leftUnit K i) (chartCoordinates K j))

theorem original_nonzero_cubic_through_other_nine_nodes (i : ActualE0PairIndex) :
    ∃ p : planeGrade K 3, p ≠ 0 ∧
      ∀ j : ActualE0PairIndex, j ≠ i → originalCobleCubicAtNode K j p.val = 0 := by
  classical
  let S := (Finset.univ : Finset ActualE0PairIndex).erase i
  let V := ↥(planeGrade K 3)
  let f : V →ₗ[K] (S → K) := LinearMap.pi (fun j : S =>
    (originalCobleCubicAtNode K j.val).toLinearMap.comp (planeGrade K 3).subtype)
  have hD : Module.finrank K V = 10 := by
    exact (literalPlaneGrade_finrank K 3).trans (by decide)
  have hC : Module.finrank K (S → K) = 9 := by
    rw [Module.finrank_pi,Fintype.card_coe]
    exact (Finset.card_erase_of_mem (Finset.mem_univ i)).trans (by decide)
  have hNot : ¬ Function.Injective f := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective h
    rw [hD,hC] at hd
    omega
  obtain ⟨p,hp,hpz⟩ := f.ker.ne_bot_iff.mp
    (fun z => hNot (LinearMap.ker_eq_bot.mp z))
  refine ⟨p,hpz,fun j hj => ?_⟩
  let k : S := ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
  exact congrFun (LinearMap.mem_ker.mp hp) k

omit [IsAlgClosed K] in
theorem literal_nonzero_cubic_restriction_ne_zero (p : planeGrade K 3) (hp : p ≠ 0) :
    literalSexticSubstitution K p.val ≠ 0 := by
  intro h
  have hb : (p.val : SexticPlanePoly K) ≠ 0 := fun e => hp (Subtype.ext e)
  have hm : p.val ∈ literalSexticProjectiveIdeal K := RingHom.mem_ker.mpr h
  rw [literalSexticOriginalProjectiveIdeal_eq_span_implicitEquation] at hm
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp hm
  have hqn : q ≠ 0 := by
    intro he
    exact hb (hq.trans (by simp [he]))
  have h₀ : p.val.totalDegree = 3 := (show p.val.IsHomogeneous 3 from p.property).totalDegree hb
  have h₁ : p.val.totalDegree = 6 + q.totalDegree := by
    rw [hq,MvPolynomial.totalDegree_mul_of_isDomain (literalSexticImplicitEquation_ne_zero K) hqn,
      literalSexticImplicitEquation_totalDegree]
  omega

end EPIPaperISexticProj.E0AlgebraicSpecialization
