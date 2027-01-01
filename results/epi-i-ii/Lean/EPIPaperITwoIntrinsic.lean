import EPIPaperITwoOff

/-! Intrinsic stalks on the actual subscheme, at and away from the marked intersection. -/
namespace EPI.Incidence.Coble.TwoBranches
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
variable {I J : X.IdealSheafData} {x : X}

structure LocalForm (K : Type u) [Field K] (D C : X.IdealSheafData) : Prop where
  subset : D ≤ C
  at_point : ∀ y : D.subscheme, D.subschemeι y ∈ C.support →
    IsClosed {y} ∧ OrdinaryStalk K (D.subscheme.presheaf.stalk y)
  away : ∀ y : D.subscheme, D.subschemeι y ∉ C.support →
    LinearStalk K (D.subscheme.presheaf.stalk y)

theorem Decomposition.localForm (s : Decomposition K I J) :
    LocalForm K (I ⊓ J) (I ⊔ J) := by
  let D := I ⊓ J
  refine ⟨inf_le_left.trans le_sup_left,?_,?_⟩
  · intro y hy
    obtain ⟨c,z,w,l,r,hz,hw,sl,sr,⟨e⟩⟩ := s.cross hy
    refine ⟨?_,z,w,l,r,hz,hw,sl,sr,⟨(D.stalkQuotientStalkIdealEquiv y).symm.trans e⟩⟩
    have eq : D.subschemeι ⁻¹' {D.subschemeι y} = {y} :=
      Set.ext fun _ => D.subschemeι.injective.eq_iff
    exact eq ▸ c.preimage D.subschemeι.continuous
  intro y hy
  have hx : D.subschemeι y ∈ D.support := D.range_subschemeι.le (Set.mem_range_self y)
  obtain ⟨z,⟨e⟩⟩ := s.off hx hy
  exact ⟨z,⟨(D.stalkQuotientStalkIdealEquiv y).symm.trans e⟩⟩

end
end EPI.Incidence.Coble.TwoBranches
