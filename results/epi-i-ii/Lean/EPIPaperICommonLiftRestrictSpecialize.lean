import EPIPaperICommonLiftPanelTransition

/-! First-order errors disappear after pullback to the closed fibre, even when the local ring has zero divisors. -/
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


theorem closed_zero {ε : Γ(Y,⊤)} (q : g.appTop ε = 0) :
    atOpen g a (baseMap O.leTop ε) = 0 := by
  refine (cut_before g a O.leTop le_top ε).trans ?_
  have d := cut_after g (show ⊤ ≤ g ⁻¹ᵁ (⊤ : Y.Opens) from le_top) U.leTop ε
  have c : atOpen g (show ⊤ ≤ g ⁻¹ᵁ (⊤ : Y.Opens) from le_top) ε = g.appTop ε :=
    ConcreteCategory.congr_hom g.appLE_eq_app ε
  exact d.symm.trans (by rw [c,q,map_zero])

theorem drop_error {ε : Γ(Y,⊤)} (q : g.appTop ε = 0)
    (k : M ⟶ N) (s : Γ(N,⊤)) (x : Γ(M,O)) (y : Γ(N,O))
    (r : N.presheaf.map O.leTop.op s = k.app O x + baseMap O.leTop ε • y) :
    ((pullback g).map k).app U (g.pullbackSectionsLE M O U a x) =
      ((pullback g).obj N).presheaf.map U.leTop.op (g.pullbackSections N ⊤ s) := by
  rw [g.pullbackSectionsLE_naturality,restrict_pull g a,r,_root_.map_add,LinearMap.map_smulₛₗ]
  have e : g.appLE O U a (baseMap O.leTop ε) = 0 := closed_zero g a q
  rw [e,zero_smul,add_zero]

end
end EPI.Incidence.Coble.TwoWeights.Lift
