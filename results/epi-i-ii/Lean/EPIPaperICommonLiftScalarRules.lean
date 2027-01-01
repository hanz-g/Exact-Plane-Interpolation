import EPIPaperICommonLiftPlaneFrames

/-! Evaluate the same scalar after restricting the domain, the chart or the structure morphism. -/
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


abbrev atOpen (g : X ⟶ Y) (a : U ≤ g ⁻¹ᵁ O) := (g.appLE O U a).hom

theorem cut_after (g : X ⟶ Y) (a : U ≤ g ⁻¹ᵁ O) (i : V ⟶ U) (r : Γ(Y,O)) :
    baseMap i (atOpen g a r) = atOpen g (i.le.trans a) r :=
  ConcreteCategory.congr_hom (g.appLE_map a i.op) r

theorem cut_before (g : X ⟶ Y) (a : U ≤ g ⁻¹ᵁ O) (i : O ⟶ P) (b : U ≤ g ⁻¹ᵁ P)
    (r : Γ(Y,P)) : atOpen g a (baseMap i r) = atOpen g b r :=
  ConcreteCategory.congr_hom (g.map_appLE a i.op) r

theorem at_comp (g : X ⟶ Y) (l : Y ⟶ Z) {T : Z.Opens}
    (a : U ≤ g ⁻¹ᵁ O) (b : O ≤ l ⁻¹ᵁ T) (k : U ≤ (g ≫ l) ⁻¹ᵁ T)
    (r : Γ(Z,T)) : atOpen g a (atOpen l b r) = atOpen (g ≫ l) k r :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE g l _ _ _ b a) r

theorem at_same {g l : X ⟶ Y} (z : g = l) (a : U ≤ g ⁻¹ᵁ O) (b : U ≤ l ⁻¹ᵁ O)
    (r : Γ(Y,O)) : atOpen g a r = atOpen l b r := by
  subst l
  rfl

theorem restrict_pull (g : X ⟶ Y) (a : U ≤ g ⁻¹ᵁ O) {M : Y.Modules} (s : Γ(M,⊤)) :
    ((pullback g).obj M).presheaf.map U.leTop.op (g.pullbackSections M ⊤ s) =
      g.pullbackSectionsLE M O U a (M.presheaf.map O.leTop.op s) := by
  rw [g.pullbackSectionsLE_map M ⊤ U le_top O.leTop a s,
    ← g.presheaf_map_pullbackSectionsLE M ⊤ ⊤ le_top U.leTop s]
  exact congrArg (((pullback g).obj M).presheaf.map U.leTop.op)
    (g.pullbackSectionsLE_self M ⊤ s).symm

end
end EPI.Incidence.Coble.TwoWeights.Lift
