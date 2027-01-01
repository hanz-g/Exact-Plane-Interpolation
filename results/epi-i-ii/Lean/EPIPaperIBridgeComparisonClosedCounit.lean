import EPIPaperIBridgeComparisonClosedImageSequence

/-! The closed counit on a quasicoherent sheaf is already invertible before passing to cohomology -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {S X C : Scheme.{u}} (k : S ⟶ X) (J : X.IdealSheafData)
variable [IsClosedImmersion k]

set_option maxRecDepth 4096 in
theorem surjective_pull (M : X.Modules) [M.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (k.pullbackSections M U) := by
  intro y
  let : Algebra Γ(X,U) Γ(S,k ⁻¹ᵁ U) := (k.app U).hom.toAlgebra
  have hs : Function.Surjective (algebraMap Γ(X,U) Γ(S,k ⁻¹ᵁ U)) := k.app_surjective U hU
  obtain ⟨s,hs⟩ := (k.pullbackSectionsEquiv M hU (hU.preimage k)).surjective.comp
    (TensorProduct.mk_surjective Γ(X,U) Γ(M,U) Γ(S,k ⁻¹ᵁ U) hs) y
  refine ⟨s,?_⟩
  rw [← k.pullbackSectionsEquiv_one_tmul M hU (hU.preimage k)]
  exact hs

theorem unit_epi (M : X.Modules) [M.IsQuasicoherent] :
    Epi ((pullbackPushforwardAdjunction k).unit.app M) := by
  apply Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
  intro U hU y
  obtain ⟨s,t⟩ := surjective_pull k M U hU y
  exact ⟨s,(k.pullbackSections_apply M U s).symm.trans t⟩

theorem closed_reflect {M N : S.Modules} (f : M ⟶ N) [IsIso ((pushforward k).map f)] :
    IsIso f := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro V
  obtain ⟨U,hU,e⟩ := k.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
  let A : X.Opens := ⟨U,hU⟩
  have eq : V = k ⁻¹ᵁ A := SetLike.ext' e.symm
  rw [eq]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ConcreteCategory.bijective_of_isIso (((pushforward k).map f).app A)

theorem closed_counit (M : S.Modules) [M.IsQuasicoherent] :
    IsIso ((pullbackPushforwardAdjunction k).counit.app M) := by
  let d := pullbackPushforwardAdjunction k
  let N := (pushforward k).obj M
  have : Epi (d.unit.app N) := unit_epi k N
  have r : d.unit.app N ≫ (pushforward k).map (d.counit.app M) = 𝟙 N :=
    d.right_triangle_components M
  have : IsIso ((pushforward k).map (d.counit.app M)) := by
    refine ⟨d.unit.app N,?_,r⟩
    apply (cancel_epi (d.unit.app N)).mp
    rw [← Category.assoc,r]
    exact (Category.id_comp (d.unit.app N)).trans (Category.comp_id (d.unit.app N)).symm
  exact closed_reflect k (d.counit.app M)

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
