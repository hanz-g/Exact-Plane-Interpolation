import BiranIINativeFlatReesCanonicalProjection
import BiranIISecondNativeExceptionalPowerOnCut

/-! The horizontal twist on the selected arm is pulled through the very same
Cartesian chart projection, with the canonical graded map. -/
namespace BiranII.SelectedReesHorizontalTwist
open AlgebraicGeometry CategoryTheory reesAlgebra
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFlatReesCanonicalProjection BiranII.SecondNativeExceptionalPowerOnCut
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (J : Ideal A)
variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)
variable {X X' : Scheme.{u}} (l : Proj (grade J) ⟶ X) (a : X' ⟶ X)
variable (l' : Proj (grade (J.map (algebraMap A B))) ⟶ X')
local notation "f" => (Proj.map (nativeFlatReesScalarGradedMap (S := B) J)
  (nativeFlatReesScalarGradedIrrelevant (S := B) J))

include x hx hJ in
theorem actual_selected_rees_horizontal_twist
    (H : f ≫ l = l' ≫ a) (N : X.Modules) (n : ℕ)
    (e : (pullback l).obj N ≅ Proj.twistingSheaf (grade J) (n : ℤ)) :
    Nonempty ((pullback l').obj ((pullback a).obj N) ≅
      Proj.twistingSheaf (grade (J.map (algebraMap A B))) (n : ℤ)) := by
  let p := nativeFlatReesScalarGradedMap (S := B) J
  have hp := nativeFlatReesScalarGradedIrrelevant (S := B) J
  let _ : IsIso (Proj.actualPositiveTwistingArrow p hp n) :=
    native_rees_parameter_cut_twisting_isIso (algebraMap A B) J p hp x hx hJ n
  exact ⟨(pullbackComp l' a).app N ≪≫ (pullbackCongr H.symm).app N ≪≫
    ((pullbackComp f l).app N).symm ≪≫ (pullback f).mapIso e ≪≫
      asIso (Proj.actualPositiveTwistingArrow p hp n)⟩

end
end BiranII.SelectedReesHorizontalTwist
