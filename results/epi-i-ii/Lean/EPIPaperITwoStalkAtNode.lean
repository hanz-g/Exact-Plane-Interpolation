import EPIPaperITwoNormalizePair

/-! Identify each of the actual non-domain stalks with the stalk of Spec K[u,v]/(uv) at its closed origin. -/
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
open MvPolynomial
variable {R : Type u} [CommRing R]

open TauCeti.NodeAlgebra TauCeti

def vertex (K : Type u) [Field K] : PrimeSpectrum (XY K) := ⟨closedIdeal K,inferInstance⟩

theorem vertex_closed (K : Type u) [Field K] : IsClosed {vertex K} := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
  exact (nodeValue K).toRingHom.ker_isMaximal_of_surjective fun a =>
    ⟨algebraMap K _ a,(nodeValue K).commutes a⟩

def node_stalk (K : Type u) [Field K] :
    Node K ≃+* ↑((SpecOf (NodeAlgebra K 0)).presheaf.stalk (vertex K)) :=
  (node_local K).trans
    (AlgebraicGeometry.Spec.stalkIso (.of (XY K)) (vertex K)).commRingCatIsoToRingEquiv.symm

theorem SplitCurve.eq_node {Y : Scheme.{u}} (s : SplitCurve K n Y) (y : Y) :
    (¬ IsDomain (Y.presheaf.stalk y)) ↔
    Nonempty (↑(Y.presheaf.stalk y) ≃+*
      ↑((SpecOf (NodeAlgebra K 0)).presheaf.stalk (vertex K))) := by
  constructor
  · intro h
    obtain ⟨e⟩ := (s.at_crossing ⟨y,h⟩).2
    exact ⟨e.trans (node_stalk K)⟩
  rintro ⟨e⟩ d
  let f := (node_stalk K).trans e.symm
  exact not_domain K (Function.Injective.isDomain f f.injective)

end
end EPI.Incidence.Coble.TwoBranches
