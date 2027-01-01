import BiranIINativePushforwardAffinePrincipalLifts

/-! A pointwise affine principal-lift neighborhood yields the actual
native pushforward exact row by choosing this genuine affine cover.
This assembles the marked and complementary open charts without
moving any labels or substituting a model. -/
namespace BiranII.NativePushforwardPointwiseAffineLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativePushforwardAffinePrincipalLifts
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_pushforward_of_pointwise_affine_lifts
    {X Y : Scheme.{u}} (p : X ⟶ Y) (C : ShortComplex X.Modules) (hC : C.ShortExact)
    (hAt : ∀ y : Y, ∃ E : Y.Opens, IsAffineOpen E ∧ y ∈ E ∧
      ∀ s : Γ(Y,E), Function.Surjective (C.g.app (p ⁻¹ᵁ Y.basicOpen s))) :
    (C.map (Scheme.Modules.pushforward p)).ShortExact := by
  classical
  choose E hAff hY hL using hAt
  have hCover : (⨆ y, E y) = ⊤ := top_unique fun y _ => Opens.mem_iSup.mpr ⟨y,hY y⟩
  exact actual_native_pushforward_shortExact_of_affine_principal_lifts p C hC E hAff hCover hL

end
end BiranII.NativePushforwardPointwiseAffineLifts
