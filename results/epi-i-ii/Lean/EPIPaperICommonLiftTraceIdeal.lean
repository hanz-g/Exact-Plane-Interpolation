import EPIPaperICommonLiftFaithful

/-! Vanishing on a second closed subscheme gives membership in the scheme-theoretic trace ideal. No reducedness, smoothness or transversality assumption. -/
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


open Scheme.IdealSheafData
variable (I J : X.IdealSheafData) (V₀ : I.subscheme.affineOpens)
  (r : V₀.val ≤ (I.subschemeι ≫ g) ⁻¹ᵁ O) (s : Γ(Y,O))

theorem trace_mem
    (q : atOpen (J.subschemeι ≫ g) (le_refl ((J.subschemeι ≫ g) ⁻¹ᵁ O)) s = 0) :
    atOpen (I.subschemeι ≫ g) r s ∈ (J.comap I.subschemeι).ideal V₀ := by
  let t := CategoryTheory.Limits.pullback.fst I.subschemeι J.subschemeι
  let u := CategoryTheory.Limits.pullback.snd I.subschemeι J.subschemeι
  have e : t ≫ I.subschemeι ≫ g = u ≫ J.subschemeι ≫ g :=
    by rw [← Category.assoc,← Category.assoc,CategoryTheory.Limits.pullback.condition]
  have b : t ⁻¹ᵁ V₀.val ≤ (t ≫ I.subschemeι ≫ g) ⁻¹ᵁ O := t.preimage_mono r
  have c : t ⁻¹ᵁ V₀.val ≤ (u ≫ J.subschemeι ≫ g) ⁻¹ᵁ O := by rwa [← e]
  change atOpen (I.subschemeι ≫ g) r s ∈ t.ker.ideal V₀
  rw [Scheme.Hom.ker_apply,RingHom.mem_ker]
  refine (ConcreteCategory.congr_hom t.appLE_eq_app _).symm.trans ?_
  refine (at_comp t _ le_rfl r b s).trans ((at_same e b c s).trans ?_)
  refine (at_comp u _ (show t ⁻¹ᵁ V₀.val ≤ u ⁻¹ᵁ ((J.subschemeι ≫ g) ⁻¹ᵁ O) from c)
    le_rfl c s).symm.trans ?_
  rw [q,map_zero]

end
end EPI.Incidence.Coble.TwoWeights.Lift
