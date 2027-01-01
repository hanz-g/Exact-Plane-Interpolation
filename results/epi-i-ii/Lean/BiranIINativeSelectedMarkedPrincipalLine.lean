import BiranIINativeThreeFactorFramedImage
import BiranIISelectedReesHorizontalTwist
import BiranIINativeSelectedReesPrincipalChart

/-! Native selected marked chart line comparison after a principal
refinement inside a genuine outer-factor frame. This is the same
D/H/V tensor on the original larger component, not a substitute line:
the true selected pullback of H and its canonical graded localization
give the final native O(n). -/
namespace BiranII.NativeSelectedMarkedPrincipalLine
open AlgebraicGeometry CategoryTheory reesAlgebra
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFlatReesCanonicalProjection BiranII.SecondNativeExceptionalPowerOnCut
open BiranII.NativeThreeFactorFramedImage
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_selected_marked_principal_line
    {X Y S P : Scheme.{u}} (b : X ⟶ Y) (d : Y ⟶ S) (w : Y ⟶ P)
    (D₀ : S.Modules) (H L : Y.Modules) (T : P.Modules)
    (e₀ : D₀ ≅ SheafOfModules.unit S.ringCatSheaf)
    (eL : L ≅ TauCeti.SheafOfModules.tensorProduct Y.sheaf ((pullback d).obj D₀)
      (TauCeti.SheafOfModules.tensorProduct Y.sheaf H ((pullback w).obj T)))
    (M : X.Modules) (eM : M ≅ (pullback b).obj L)
    {A : Type u} [CommRing A] (J : Ideal A) (g : A)
    {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
    (hJ : Ideal.span (Set.range x) = J)
    (l : Proj (grade J) ⟶ X) (n : ℕ)
    (eH : (pullback l).obj ((pullback b).obj H) ≅ Proj.twistingSheaf (grade J) (n : ℤ))
    (Q : P.Opens) (eT : SheafOfModules.unit Q.toScheme.ringCatSheaf ≅ T.restrict Q.ι) :
    let B := Localization.Away g
    let JB := J.map (algebraMap A B)
    let gr := nativeFlatReesScalarGradedMap (S := B) J
    let hi := nativeFlatReesScalarGradedIrrelevant (S := B) J
    let f : Proj (grade JB) ⟶ Proj (grade J) := Proj.map gr hi
    let j : Proj (grade JB) ⟶ X := f ≫ l
    ∀ (_hQ : Set.range ((j ≫ b) ≫ w) ⊆ Set.range Q.ι),
      Nonempty ((pullback j).obj M ≅ Proj.twistingSheaf (grade JB) (n : ℤ)) := by
  intro B JB gr hi f j hQ
  let _ : IsIso (Proj.actualPositiveTwistingArrow gr hi n) :=
    native_rees_parameter_cut_twisting_isIso (algebraMap A B) J gr hi x hx hJ n
  let eH' : (pullback j).obj ((pullback b).obj H) ≅ Proj.twistingSheaf (grade JB) (n : ℤ) :=
    ((pullbackComp f l).app ((pullback b).obj H)).symm ≪≫
      (pullback f).mapIso eH ≪≫ asIso (Proj.actualPositiveTwistingArrow gr hi n)
  obtain ⟨eMid⟩ := actual_native_three_factor_framed_image (j ≫ b) d w Q hQ D₀ H L T e₀ eT eL
  exact ⟨(pullback j).mapIso eM ≪≫ (pullbackComp j b).app L ≪≫ eMid ≪≫
    ((pullbackComp j b).app H).symm ≪≫ eH'⟩

end
end BiranII.NativeSelectedMarkedPrincipalLine
