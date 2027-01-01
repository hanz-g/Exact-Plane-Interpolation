import EPIPaperICommonLiftReciprocal

/-! The actual projective transition has reciprocal and regular rescaled plane coordinates on the smaller chart. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {d : ℕ}

variable {X Y Z : Scheme.{u}} {U V : X.Opens} {O P : Y.Opens}

variable (g : X ⟶ PlaneProj R) (a : U ≤ g ⁻¹ᵁ face R 0)
  {i : Fin 3} (b : V ≤ g ⁻¹ᵁ face R i) (l : U ⟶ V)

open EPI.PolynomialJet
open CentralJets
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {f : Bin K}
  {S T : Type u} [CommRing S] [CommRing T]


include b in
theorem at_infinity (τ : K →+* R) (φ : Coord f →+* S) (ρ : T →+* S)
    (α : Γ(X,U) →+* S) (h : ∀ p, φ (res f p) = α (affineRing g a (MvPolynomial.map τ p)))
    (k : ∀ t, α (baseMap l t) ∈ ρ.range) :
    ∃ y : S, α (atOpen g a (ratio R i)) * y = 1 ∧ Reciprocal φ ρ y := by
  obtain ⟨y,z,c,u⟩ := reciprocal_values g a b l
  refine ⟨_,(map_mul α _ _).symm.trans ((congrArg α z).trans (map_one α)),k y,?_,?_⟩
  · intro r
    obtain ⟨x,p⟩ := c (τ r)
    rw [h,MvPolynomial.map_C,← p]
    exact k x
  intro j
  obtain ⟨x,p⟩ := u j
  rw [h,MvPolynomial.map_X,← map_mul,← p]
  exact k x

end
end EPI.Incidence.Coble.TwoWeights.Lift
