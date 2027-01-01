import BiranIINativeGenericPointLineFlasque
import BiranIINativePushforwardTwoArmExact
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.Topology.Sheaves.Flasque.Basic

/-! Actual H¹ vanishing on the same preimage principal basis obtained
from the native generic-line resolution and its proven section lifts.
This keeps the selected D fixed for the subsequent genuine two-arm
higher acyclicity proof. It does not infer higher vanishing from H¹. -/
namespace BiranII.NativePrincipalBasisHOne
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativeGenericPointLineResolution BiranII.NativeGenericPointLineFlasque
open BiranII.NativePushforwardTwoArmExact
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_generic_line_HOne_on_of_lift
    {X : Scheme.{u}} [IsIntegral X] (M : X.Modules)
    (hM : HasNativeCofinalFrames M) (W : X.Opens)
    (hLift : Function.Surjective ((nativeGenericLineResolutionRow M).g.app W)) :
    Subsingleton (cohomologyOn M 1 W) := by
  let S := nativeGenericLineResolutionRow M
  have hS : S.ShortExact := actual_native_generic_line_resolution_shortExact M hM
  let F := S.map (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X)
  have hF : F.ShortExact := TauCeti.AlgebraicGeometry.Scheme.Modules.shortExact_map_toSheaf hS
  let _ : TopCat.Presheaf.IsFlasque F.X₂.obj :=
    actual_native_generic_line_middle_isFlasque M
  have h₂ : Subsingleton (F.X₂.H' 1 W) :=
    TauCeti.Topology.subsingleton_H'_succ_of_isFlasque F.X₂ 0 W
  exact CategoryTheory.Sheaf.H'.subsingleton_X₁_one hF W hLift h₂

theorem actual_native_principal_basis_HOne_of_generic_line_lifts
    {X Y : Scheme.{u}} [IsIntegral X] (p : X ⟶ Y)
    (M : X.Modules) (hM : HasNativeCofinalFrames M)
    {ι : Type v} (D : ι → Y.Opens)
    (hAff : ∀ i, IsAffineOpen (D i)) (hCov : (⨆ i, D i) = ⊤)
    (hLift : ∀ i (s : Γ(Y,D i)),
      Function.Surjective ((nativeGenericLineResolutionRow M).g.app (p ⁻¹ᵁ Y.basicOpen s))) :
    let V : (Σ i : ι, Γ(Y,D i)) → Y.Opens := fun a => Y.basicOpen a.2
    Opens.IsBasis (Set.range V) ∧
      ∀ a, Subsingleton (cohomologyOn M 1 (p ⁻¹ᵁ V a)) := by
  intro V
  refine ⟨actual_affine_cover_principal_basis D hAff hCov,?_⟩
  intro a
  exact actual_native_generic_line_HOne_on_of_lift M hM (p ⁻¹ᵁ V a) (hLift a.1 a.2)

end
end BiranII.NativePrincipalBasisHOne
