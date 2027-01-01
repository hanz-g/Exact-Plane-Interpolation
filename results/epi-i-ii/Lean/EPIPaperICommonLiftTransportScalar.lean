import EPIPaperICommonLiftTransportFrame

/-! Compute both scalar maps by composition before restricting the line frame to the divisor. -/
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


theorem transport_value {s : Γ(M,O)} (r : Γ(Y,O)) (c : s = r • e.section₀) :
    j.pullbackSectionsLE A (g ⁻¹ᵁ O) D a
      (d.inv.app (g ⁻¹ᵁ O) (g.pullbackSections M O s)) =
        atOpen (j ≫ g) a r • (transport g d j a e).section₀ := by
  let h : g ⁻¹ᵁ O ≤ g ⁻¹ᵁ O := le_rfl
  rw [← g.pullbackSectionsLE_self M O s,c,LinearMap.map_smulₛₗ,d.inv.app_smul,
    LinearMap.map_smulₛₗ,g.pullbackSectionsLE_self]
  exact congrArg (fun x => x • (transport g d j a e).section₀)
    (at_comp j g a h a r)

theorem transport_change {D' : Z.Opens} {P₁ : Y.Opens} (e' : LineFrame M P) (m : P₁ ⟶ O) (l : P₁ ⟶ P)
    (b : W ≤ (j ≫ g) ⁻¹ᵁ P₁) (q : D' ≤ (j ≫ g) ⁻¹ᵁ P) (i : W ⟶ D) (k : W ⟶ D')
    (r : Γ(Y,P₁)) (c : (e'.restrict l).section₀ = r • (e.restrict m).section₀) :
    ((transport g d j q e').restrict k).section₀ =
      atOpen (j ≫ g) b r • ((transport g d j a e).restrict i).section₀ := by
  rw [transported g d j q e' k l b, transported g d j a e i m b]
  exact transport_value g d j b (e.restrict m) r c

end
end EPI.Incidence.Coble.TwoWeights.Lift
