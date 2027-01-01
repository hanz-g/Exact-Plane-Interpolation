import EPI.SeamJacobianOpenCriterion

/-! Every prime admits a rational specialization in any prescribed open neighbourhood over an algebraically closed field. -/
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
def fieldPoint (K : Type u) [Field K] : SpecOf K :=
  (⟨⊥,inferInstance⟩ : PrimeSpectrum K)

def atCoord (z : Fin 2 → K) : SpecOf (Bin K) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval z)) (fieldPoint K)

theorem atCoord_mem (z : Fin 2 → K) (f : Bin K) :
    f ∈ (atCoord z).asIdeal ↔ MvPolynomial.eval z f = 0 := Iff.rfl

theorem choose_point [IsAlgClosed K] (P : Ideal (Bin K)) [P.IsPrime] {d : Bin K}
    (w : d ∉ P) : ∃ z, P ≤ (atCoord z).asIdeal ∧ MvPolynomial.eval z d ≠ 0 := by
  by_contra! h
  apply w
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) P]
  intro z t
  rw [aeval_eq_eval]
  apply h
  intro a m
  exact (atCoord_mem z a).mpr (by rw [← aeval_eq_eval];exact t a m)

set_option backward.isDefEq.respectTransparency false in
theorem in_open [IsAlgClosed K] (U : (SpecOf (Bin K)).Opens) {x : SpecOf (Bin K)}
    (p : x ∈ U) : ∃ z, x.asIdeal ≤ (atCoord z).asIdeal ∧ atCoord z ∈ U := by
  obtain ⟨_,⟨r,rfl⟩,v,o⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens
    (R:=Bin K)).exists_subset_of_mem_open p U.isOpen
  obtain ⟨z,l,w⟩ := choose_point x.asIdeal (d:=r) v
  exact ⟨z,l,o (fun a => w ((atCoord_mem z r).mp a))⟩

end
end EPI.Incidence.Coble.JacobianOpen
