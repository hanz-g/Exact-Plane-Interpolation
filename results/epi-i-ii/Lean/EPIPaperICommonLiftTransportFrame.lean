import EPIPaperICommonLiftSpecialization

/-! Transport auxiliary twists to any closed subscheme and restrict along both legs at once. -/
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


def transport : LineFrame ((pullback j).obj A) D :=
  ((e.onPreimage g).via d.symm).over j a

theorem transported (i : W ⟶ D) (l : P ⟶ O) (b : W ≤ (j ≫ g) ⁻¹ᵁ P) :
    ((transport g d j a e).restrict i).section₀ =
      (transport g d j b (e.restrict l)).section₀ := by
  let f := homOfLE (g.preimage_mono l.le)
  have c : A.presheaf.map f.op (d.inv.app (g ⁻¹ᵁ O) (g.pullbackSections M O e.section₀)) =
      d.inv.app (g ⁻¹ᵁ P) (g.pullbackSections M P (M.presheaf.map l.op e.section₀)) := by
    refine (Hom.naturality_apply d.inv f _).symm.trans (congrArg (d.inv.app (g ⁻¹ᵁ P)) ?_)
    refine (g.pullbackSectionsLE_map M O (g ⁻¹ᵁ P) f.le l le_rfl e.section₀).symm.trans ?_
    exact g.pullbackSectionsLE_self M P _
  refine (pull_restrict ((e.onPreimage g).via d.symm) a i).trans ?_
  refine (j.pullbackSectionsLE_map A (g ⁻¹ᵁ O) W (i.le.trans a) f b _).symm.trans ?_
  exact congrArg (j.pullbackSectionsLE A (g ⁻¹ᵁ P) W b) c

end
end EPI.Incidence.Coble.TwoWeights.Lift
