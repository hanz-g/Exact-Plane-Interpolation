import EPIPaperICommonLiftOwnZero

/-! A section vanishing on the divisor has zero scalar there in every compatible frame. -/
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


theorem local_vanish {y : Γ(A,⊤)} {s : Γ(M,O)}
    (m : j.pullbackSections A ⊤ y = 0)
    (t : g.pullbackSections M O s = d.hom.app (g ⁻¹ᵁ O)
      (A.presheaf.map (g ⁻¹ᵁ O).leTop.op y))
    (r : Γ(Y,O)) (c : s = r • e.section₀) :
    atOpen (j ≫ g) a r = 0 := by
  rw [← read_transport g d j a e t r c,m]
  apply ((transport g d j a e).read_eq _ _).mpr
  rw [zero_smul]
  exact _root_.map_zero (((pullback j).obj A).presheaf.map D.leTop.op).hom

end
end EPI.Incidence.Coble.TwoWeights.Lift
