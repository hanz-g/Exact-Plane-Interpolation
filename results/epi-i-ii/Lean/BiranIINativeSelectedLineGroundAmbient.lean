import BiranIINativeSelectedLineGroundComparison

namespace BiranII.NativeSelectedLineGroundAmbient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeSelectedLineGroundComparison BiranII.NativeSelectedProjectionUniqueness
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_selected_line_same_ground_and_ambient
    {B E V X T Z P S : Scheme.{u}} [IsIntegral E] [T.IsSeparated]
    (p : B ⟶ E) (W : E.Opens) (off : W.toScheme ⟶ B)
    (hW : (W : Set ↥E).Nonempty) (hOff : off ≫ p = W.ι)
    (e : E ⟶ V) (v : V ⟶ X) (c : X ⟶ Z)
    (old can : V ⟶ T) (j : T ⟶ Z) [Mono j]
    (hOld : (p ≫ (e ≫ old)) ≫ j = (p ≫ (e ≫ v)) ≫ c)
    (hCan : can ≫ j = v ≫ c)
    (r : T ⟶ S) (rE : E ⟶ S)
    (hIso : IsIso (e ≫ can)) (hGround : (e ≫ can) ≫ r = rE)
    (a : T ≅ P) (rP : P ⟶ S) (ha : a.hom ≫ rP = r) :
    let w := (e ≫ old) ≫ a.hom
    IsIso w ∧ w ≫ rP = rE ∧
      (e ≫ old) ≫ j = (e ≫ v) ≫ c := by
  intro w
  obtain ⟨hWiso,hWground⟩ := actual_native_selected_line_same_ground p W off hW hOff e v c old can j
    hOld hCan r rE hIso hGround a rP ha
  have hCan' : (p ≫ (e ≫ can)) ≫ j = (p ≫ (e ≫ v)) ≫ c := by
    simp only [Category.assoc,hCan]
  have hEq := actual_native_same_projection_of_off_arm p W off hW hOff (e ≫ old) (e ≫ can) j
    (hOld.trans hCan'.symm)
  exact ⟨hWiso,hWground, (congrArg (· ≫ j) hEq).trans
    ((Category.assoc e can j).trans ((congrArg (e ≫ ·) hCan).trans (Category.assoc e v c).symm))⟩

end
end BiranII.NativeSelectedLineGroundAmbient
