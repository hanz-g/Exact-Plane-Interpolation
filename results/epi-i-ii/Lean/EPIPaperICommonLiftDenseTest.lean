import EPIPaperICommonLiftActualAtlas

/-! A regular function on an integral source cannot vanish on a nonempty subopen if a single point sees a unit. -/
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

variable {X Y Z : Scheme.{u}} {U V : X.Opens} {O P : Y.Opens} {M N : Y.Modules}
  (g : X ⟶ Y) (a : U ≤ g ⁻¹ᵁ O)


open Copies (SpecOf)

theorem detected [IsIntegral X] (t : Nonempty U) {x : X} (r : Γ(Y,O))
    (h : g x ∈ Y.basicOpen r) : atOpen g a r ≠ 0 := by
  intro z
  obtain ⟨u⟩ := t
  obtain ⟨y,p⟩ := nonempty_preirreducible_inter U.isOpen (g ⁻¹ᵁ Y.basicOpen r).isOpen
    ⟨u.val,u.property⟩ ⟨x,h⟩
  have l : y ∈ X.basicOpen (g.appLE O U a r) :=
    (Scheme.basicOpen_appLE g U O a r).symm ▸
      (show y ∈ U ⊓ g ⁻¹ᵁ Y.basicOpen r from p)
  change g.appLE O U a r = 0 at z
  rw [z,X.basicOpen_zero] at l
  exact l

theorem plane_detect {R : Type u} [CommRing R] [IsIntegral X]
    (π : X ⟶ PlaneProj R) (l : U ≤ π ⁻¹ᵁ face R 0)
    (t : Nonempty U) {x : X} (p : SpecOf (Bin R))
    (h : π x = front R p) (q : Bin R)
    (z : affineRing π l q = 0) : q ∈ p.asIdeal := by
  by_contra n
  refine detected π l t (x:=x) (planeRing R q) ?_ z
  rw [h]
  change p ∈ front R ⁻¹ᵁ (PlaneProj R).basicOpen (planeRing R q)
  rw [front_basic]
  exact n

end
end EPI.Incidence.Coble.TwoWeights.Lift
