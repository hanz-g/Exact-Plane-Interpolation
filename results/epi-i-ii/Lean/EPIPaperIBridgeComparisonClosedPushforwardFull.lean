import EPIPaperIBridgeComparisonClosedCounit

/-! Lifting a morphism of direct images when the source is quasicoherent -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {S X C : Scheme.{u}} (k : S ⟶ X) (J : X.IdealSheafData)
variable [IsClosedImmersion k] (h : k.ker ≤ J)

omit [IsClosedImmersion k] in
theorem transpose_zero {M : X.Modules} {N : S.Modules} :
    (pullbackPushforwardAdjunction k).homEquiv M N 0 = 0 := by
  rw [Adjunction.homEquiv_unit,Functor.map_zero,comp_zero]

theorem lift_closed {M N : S.Modules} [M.IsQuasicoherent]
    (f : (pushforward k).obj M ⟶ (pushforward k).obj N) :
    ∃ g : M ⟶ N, (pushforward k).map g = f := by
  let d := pullbackPushforwardAdjunction k
  have : IsIso (d.counit.app M) := closed_counit k M
  let g := inv (d.counit.app M) ≫ (d.homEquiv _ _).symm f
  have p : d.counit.app M ≫ g = (d.homEquiv _ _).symm f := IsIso.hom_inv_id_assoc _ _
  have r : d.homEquiv _ _ (d.counit.app M) = 𝟙 _ :=
    (d.homEquiv_unit _ _ _).trans (d.right_triangle_components M)
  have t := d.homEquiv_naturality_right (d.counit.app M) g
  rw [r,p,Equiv.apply_symm_apply,Category.id_comp] at t
  exact ⟨g,t.symm⟩

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
