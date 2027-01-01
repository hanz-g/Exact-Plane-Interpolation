import EPI.SeamJacobianOpenPoints

/-! Local smoothness certified by ordinary derivatives at field points on an open set or the exceptional axis. -/
namespace EPI.Incidence.Coble.JacobianOpen
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.RelativeCurve
variable {K : Type u} [Field K] {R : Type u} [CommRing R]
variable {X Y Z B : Scheme.{u}}
open EPI.Incidence.Coble.ValuedArc
variable {x : SpecOf (Bin K)} {F : Bin K}

theorem regular_of_specialization {z : Fin 2 → K} (l : x.asIdeal ≤ (atCoord z).asIdeal)
    (h : ¬ Singular z F) : RegularAtPrime F x := by
  intro w
  by_contra! q
  exact h ⟨(atCoord_mem z _).mp (l w),fun i => (atCoord_mem z _).mp (l (q i))⟩

theorem away [IsAlgClosed K] (U : (SpecOf (Bin K)).Opens) (p : x ∈ U)
    (h : ∀ z, atCoord z ∈ U → ¬ Singular z F) :
    At (principal F) (Copies.projection K (Bin K)) x := by
  obtain ⟨z,l,t⟩ := in_open U p
  exact criterion (regular_of_specialization l (h z t))

theorem on_axis [IsAlgClosed K] (w : MvPolynomial.X 0 ∈ x.asIdeal)
    (h : ∀ z, z 0 = 0 → ¬ Singular z F) :
    At (principal F) (Copies.projection K (Bin K)) x := by
  obtain ⟨z,l,_⟩ := in_open ⊤ (show x ∈ (⊤ : (SpecOf (Bin K)).Opens) from trivial)
  have e := (atCoord_mem z _).mp (l w)
  rw [eval_X] at e
  exact criterion (regular_of_specialization l (h z e))

end
end EPI.Incidence.Coble.JacobianOpen
