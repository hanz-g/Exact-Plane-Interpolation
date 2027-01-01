import EPIPaperICommonLiftAtInfinity

/-! Extend a polynomial using a global homogeneous representative. Only degree zero and one are needed for the change-of-chart test. -/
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

open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPI.PolynomialJet


theorem homogeneous_lift {p : Bin R} (h : p.totalDegree ≤ d) :
    ∃ F : planeGrading R d, Hartogs.value F = p := by
  obtain ⟨F,t⟩ := (homogeneousChartEquiv R d).surjective
    ⟨p,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr h⟩
  exact ⟨F,congrArg Subtype.val t⟩

include b in
theorem extend_degree {p : Bin R} (h : p.totalDegree ≤ d) :
    ∃ x : Γ(X,V), affineRing g a p = baseMap l x * atOpen g a (ratio R i) ^ d := by
  obtain ⟨F,rfl⟩ := homogeneous_lift h
  exact read_other g a b l F

include b in
theorem reciprocal_values :
    ∃ y : Γ(X,V), atOpen g a (ratio R i) * baseMap l y = 1 ∧
      (∀ r : R, ∃ x, baseMap l x = affineRing g a (MvPolynomial.C r)) ∧
      (∀ j, ∃ x, baseMap l x = baseMap l y * affineRing g a (MvPolynomial.X j)) := by
  obtain ⟨y,u⟩ := extend_degree g a b l (p:=1) (d:=1) (by simp)
  rw [map_one,pow_one,mul_comm] at u
  refine ⟨y,u.symm,fun r => ?_,fun j => ?_⟩
  · obtain ⟨x,h⟩ := extend_degree g a b l (p:=MvPolynomial.C r) (d:=0) (by simp)
    exact ⟨x,by rwa [pow_zero,mul_one,eq_comm] at h⟩
  obtain ⟨x,h⟩ := extend_degree g a b l (p:=MvPolynomial.X j) (d:=1)
    (by
      cases subsingleton_or_nontrivial R with
      | inl h => rw [Subsingleton.elim (MvPolynomial.X j : Bin R) 0]; simp
      | inr h => simp)
  exact ⟨x,by rw [h,pow_one,mul_comm (baseMap l y),mul_assoc,← u,mul_one]⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
