import BiranIINativePulledLineComposition

/-! Three literal pullback legs of one native homogeneous section:
actual selected plane map, original closed marked immersion and
the genuine affine jet quotient isomorphism. -/
namespace BiranII.NativePulledLineComposition
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules BiranII.NativePullbackTopUnitNaturality
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeActualPulledLineThreeComposition
    {P E Z W : Scheme.{u}} (a : E ⟶ P) (i : Z ⟶ E) (b : W ⟶ Z)
    (L : P.Modules) (Q : E.Modules) (eQ : (pullback a).obj L ≅ Q) :
    (pullback b).obj ((pullback i).obj Q) ≅ (pullback (b ≫ (i ≫ a))).obj L :=
  nativeActualPulledLineComposition (i ≫ a) b L ((pullback i).obj Q)
    (nativeActualPulledLineComposition a i L Q eQ).symm

theorem actual_native_pulled_line_three_composition_unit
    {P E Z W : Scheme.{u}} (a : E ⟶ P) (i : Z ⟶ E) (b : W ⟶ Z)
    (L : P.Modules) (Q : E.Modules) (eQ : (pullback a).obj L ≅ Q)
    (s : Γ(L,⊤)) :
    (nativeActualPulledLineThreeComposition a i b L Q eQ).hom.app ⊤
      (((pullbackPushforwardAdjunction b).unit.app ((pullback i).obj Q)).app ⊤
        (((pullbackPushforwardAdjunction i).unit.app Q).app ⊤
          (eQ.hom.app ⊤ (((pullbackPushforwardAdjunction a).unit.app L).app ⊤ s)))) =
      ((pullbackPushforwardAdjunction (b ≫ (i ≫ a))).unit.app L).app ⊤ s := by
  let T := (pullback i).obj Q
  let c₁ := nativeActualPulledLineComposition a i L Q eQ
  let z : Γ(T,⊤) := ((pullbackPushforwardAdjunction i).unit.app Q).app ⊤
    (eQ.hom.app ⊤ (((pullbackPushforwardAdjunction a).unit.app L).app ⊤ s))
  let z₁ : Γ((pullback (i ≫ a)).obj L,⊤) :=
    ((pullbackPushforwardAdjunction (i ≫ a)).unit.app L).app ⊤ s
  have hz : c₁.hom.app ⊤ z = z₁ :=
    actual_native_pulled_line_composition_unit a i L Q eQ s
  have hz' : c₁.inv.app ⊤ z₁ = z :=
    (congrArg (fun x => c₁.inv.app ⊤ x) hz.symm).trans
      (congrArg (fun t : T ⟶ T => t.app ⊤ z) c₁.hom_inv_id)
  change (nativeActualPulledLineComposition (i ≫ a) b L T c₁.symm).hom.app ⊤
    (((pullbackPushforwardAdjunction b).unit.app T).app ⊤ z) = _
  rw [← hz']
  exact actual_native_pulled_line_composition_unit (i ≫ a) b L T c₁.symm s

end
end BiranII.NativePulledLineComposition
