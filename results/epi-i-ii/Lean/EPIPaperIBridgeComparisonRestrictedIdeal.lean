import TauCeti.AlgebraicGeometry.IdealSheaf.QuotientSequence
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

/-! The image ideal along any closed immersion is a quotient by the original kernel when that kernel is contained -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {S X C : Scheme.{u}} (k : S ⟶ X) (J : X.IdealSheafData)

def restrict : J.sheaf ⟶ (pushforward k).obj (J.comap k).sheaf :=
  (pullbackPushforwardAdjunction k).unit.app J.sheaf ≫
    (pushforward k).map (J.pullbackSheafHom k)

theorem restrict_section {U : X.Opens} (s : Γ(J.sheaf,U)) :
    (J.comap k).sheafι.app (k ⁻¹ᵁ U) ((restrict k J).app U s) =
      k.app U (J.sheafι.app U s) := by
  change (J.comap k).sheafι.app (k ⁻¹ᵁ U) ((J.pullbackSheafHom k).app (k ⁻¹ᵁ U)
    (((pullbackPushforwardAdjunction k).unit.app J.sheaf).app U s)) = _
  rw [pullbackSheafHom_app_unit_app,sheafι_app_sectionMk]

theorem restrict_raw [IsClosedImmersion k] (U : X.Opens) (hU : IsAffineOpen U)
    (x : Γ(S,k ⁻¹ᵁ U)) (a : x ∈ (J.comap k).sections (k ⁻¹ᵁ U)) :
    ∃ t : Γ(X,U), t ∈ J.sections U ∧ k.app U t = x := by
  let A : X.affineOpens := ⟨U,hU⟩
  let V : S.affineOpens := ⟨k ⁻¹ᵁ U,hU.preimage k⟩
  have e : (J.comap k).sections (k ⁻¹ᵁ U) = (J.sections U).map (k.app U).hom := by
    have b := ideal_comap_of_le J k A V le_rfl
    dsimp only [A,V] at b
    rw [Scheme.Hom.appLE_eq_app] at b
    exact ((J.comap k).sections_eq_ideal V).trans
      (b.trans (congrArg (fun I => Ideal.map (k.app U).hom I) (J.sections_eq_ideal A).symm))
  rw [e] at a
  exact (Ideal.mem_map_iff_of_surjective _ (k.app_surjective U hU)).mp a

theorem restrict_epi [IsClosedImmersion k] : Epi (restrict k J) := by
  apply Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
  intro U hU s
  obtain ⟨x,hx,b⟩ := restrict_raw k J U hU _ ((J.comap k).sheafι_app_mem (k ⁻¹ᵁ U) s)
  refine ⟨J.sectionMk x hx,(J.comap k).sheafι_app_injective (k ⁻¹ᵁ U) ?_⟩
  exact (restrict_section k J (J.sectionMk x hx)).trans
    ((congrArg (fun a => k.app U a) (J.sheafι_app_sectionMk x hx)).trans b)

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
