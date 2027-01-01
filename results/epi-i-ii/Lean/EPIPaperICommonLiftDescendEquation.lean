import EPIPaperICommonLiftRestrictSpecialize

/-! Descent of an equation through a square of line bundles with monic central inclusion. -/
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


variable {A B : X.Modules} (k : M ⟶ N) (u : A ⟶ B) [Mono u]
  (d : A ≅ (pullback g).obj M) (e : (pullback g).obj N ≅ B)
  (p : d.hom ≫ (pullback g).map k = u ≫ e.inv)

include p in
theorem descent_mono : Mono ((pullback g).map k) := by
  have c : (pullback g).map k = d.inv ≫ u ≫ e.inv := by
    rw [← p, Iso.inv_hom_id_assoc]
  rw [c]
  infer_instance

include p in
theorem descend {s : Γ(N,⊤)} {y : Γ(A,⊤)}
    (r : e.hom.app ⊤ (g.pullbackSections N ⊤ s) = u.app ⊤ y)
    {x : Γ(M,O)}
    (t : ((pullback g).map k).app U (g.pullbackSectionsLE M O U a x) =
      ((pullback g).obj N).presheaf.map U.leTop.op (g.pullbackSections N ⊤ s)) :
    g.pullbackSectionsLE M O U a x = d.hom.app U (A.presheaf.map U.leTop.op y) := by
  have := descent_mono g k u d e p
  apply mono_section ((pullback g).map k) U
  rw [t,Hom.naturality_apply d.hom,Hom.naturality_apply]
  apply congrArg (((pullback g).obj N).presheaf.map U.leTop.op)
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective
  rw [r]
  exact congrArg (fun f : A ⟶ B => f.app ⊤ y) (show u = (d.hom ≫ (pullback g).map k) ≫ e.hom by
    rw [p,Category.assoc,Iso.inv_hom_id,Category.comp_id])

end
end EPI.Incidence.Coble.TwoWeights.Lift
