import BiranIIIdealModuleOpenRestriction
import BiranIIOriginalFirstNativeExceptionalTwistPowerIso

/-! Once the actual horizontal schematic ideal is pinned on the two
literal open lifts, its actual pulled module is the true native twist.
No global regular-atlas elaboration or arbitrary isomorphic model is
needed; the exact open ideal pullback is used twice. -/
namespace BiranII.NativeHorizontalOpenIdealTwist
open AlgebraicGeometry CategoryTheory reesAlgebra
open AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.OriginalFirstNativeExceptionalTwistPowerIso BiranII.IdealModuleOpenRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_horizontal_twist_of_open_ideal
    {A : Type u} [CommRing A] (J : Ideal A) (n : ℕ)
    {X Y : Scheme.{u}} (H : X.IdealSheafData)
    (b : Y ⟶ X) [IsOpenImmersion b]
    (l : Proj (grade J) ⟶ Y) [IsOpenImmersion l]
    (hH : (H.comap b).comap l = firstNativeExceptionalIdealSheaf J ^ n)
    (x : Fin 2 → A) (hx : ∀ i, x i ∈ J) (hJ : Ideal.span (Set.range x) = J) :
    Nonempty ((pullback l).obj ((pullback b).obj H.sheaf) ≅
      Proj.twistingSheaf (grade J) (n : ℤ)) := by
  let e₀ := actualIdealOpenPullbackIso H b
  let e₁ := actualIdealOpenPullbackIso (H.comap b) l
  let e₂ := eqToIso (congrArg (fun I : (Proj (grade J)).IdealSheafData => I.sheaf) hH)
  exact ⟨(pullback l).mapIso e₀ ≪≫ e₁ ≪≫ e₂ ≪≫
    (originalFirstNativeExceptionalTwistPowerIso J x hx hJ n).symm⟩
end
end BiranII.NativeHorizontalOpenIdealTwist
