import EPIPaperICommonLiftTransportScalar

/-! Read a central section restricted to the divisor in its transported frame. -/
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


variable {X Y Z : Scheme.{u}} {U V : X.Opens} {O P : Y.Opens} {D W : Z.Opens}
  {M : Y.Modules} {A : X.Modules} (g : X ⟶ Y) (d : A ≅ (pullback g).obj M)
  (j : Z ⟶ X) (a : D ≤ (j ≫ g) ⁻¹ᵁ O) (e : LineFrame M O)


theorem read_transport {y : Γ(A,⊤)} {s : Γ(M,O)}
    (t : g.pullbackSections M O s = d.hom.app (g ⁻¹ᵁ O)
      (A.presheaf.map (g ⁻¹ᵁ O).leTop.op y))
    (r : Γ(Y,O)) (c : s = r • e.section₀) :
    (transport g d j a e).read (j.pullbackSections A ⊤ y) = atOpen (j ≫ g) a r := by
  apply ((transport g d j a e).read_eq _ _).mpr
  have k : d.inv.app (g ⁻¹ᵁ O) (g.pullbackSections M O s) =
      A.presheaf.map (g ⁻¹ᵁ O).leTop.op y :=
    (congrArg (d.inv.app (g ⁻¹ᵁ O)) t).trans
      (congrArg (fun m : A ⟶ A => m.app (g ⁻¹ᵁ O)
        (A.presheaf.map (g ⁻¹ᵁ O).leTop.op y)) d.hom_inv_id)
  refine (restrict_pull j (show D ≤ j ⁻¹ᵁ (g ⁻¹ᵁ O) from a) y).trans ?_
  exact (congrArg (j.pullbackSectionsLE A (g ⁻¹ᵁ O) D a) k.symm).trans
    (transport_value g d j a e r c)

end
end EPI.Incidence.Coble.TwoWeights.Lift
