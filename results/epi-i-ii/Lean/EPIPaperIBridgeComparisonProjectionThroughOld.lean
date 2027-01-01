import EPIPaperIBridgeComparisonClosedPushforwardFull

/-! An arrow from the center ideal that kills the disk parameter descends to the actual old ideal -/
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
local notation "K₁" => (Scheme.Modules.pullback k)

theorem old_factor {N : S.Modules} (w : (K₁).obj J.sheaf ⟶ N)
    (z : (K₁).map (k.ker.sheafHomOfLE h) ≫ w = 0) :
    ∃ f : (J.comap k).sheaf ⟶ N, J.pullbackSheafHom k ≫ f = w := by
  let d := pullbackPushforwardAdjunction k
  have hz : k.ker.sheafHomOfLE h ≫ d.homEquiv _ _ w = 0 := by
    rw [← d.homEquiv_naturality_left,z]
    exact transpose_zero k
  obtain ⟨f,hf⟩ := CokernelCofork.IsColimit.desc' (closed_ideal_sequence k J h).gIsCokernel
    (d.homEquiv _ _ w) hz
  obtain ⟨g,hg⟩ := lift_closed k (M:=(J.comap k).sheaf) f
  refine ⟨g,(d.homEquiv _ _).injective ?_⟩
  rw [d.homEquiv_naturality_right,hg,d.homEquiv_unit]
  exact hf

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
