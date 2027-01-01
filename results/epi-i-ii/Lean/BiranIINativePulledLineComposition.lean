import BiranIINativePullbackTopUnitNaturality

/-! Actual selected native line pullback through a specified iso
and the subsequent true marked closed immersion; no choice of section
coordinates. This is the actual two adjunction unit composites. -/
namespace BiranII.NativePulledLineComposition
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules BiranII.NativePullbackTopUnitNaturality
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeActualPulledLineComposition
    {P E Z : Scheme.{u}} (a : E ⟶ P) (i : Z ⟶ E)
    (L : P.Modules) (Q : E.Modules) (eQ : (pullback a).obj L ≅ Q) :
    (pullback i).obj Q ≅ (pullback (i ≫ a)).obj L :=
  (pullback i).mapIso eQ.symm ≪≫ (pullbackComp i a).app L

theorem actual_native_pulled_line_composition_unit
    {P E Z : Scheme.{u}} (a : E ⟶ P) (i : Z ⟶ E)
    (L : P.Modules) (Q : E.Modules) (eQ : (pullback a).obj L ≅ Q)
    (s : Γ(L,⊤)) :
    (nativeActualPulledLineComposition a i L Q eQ).hom.app ⊤
      (((pullbackPushforwardAdjunction i).unit.app Q).app ⊤
        (eQ.hom.app ⊤ (((pullbackPushforwardAdjunction a).unit.app L).app ⊤ s))) =
      ((pullbackPushforwardAdjunction (i ≫ a)).unit.app L).app ⊤ s := by
  let T := (pullback a).obj L
  let t : Γ(T,⊤) := ((pullbackPushforwardAdjunction a).unit.app L).app ⊤ s
  let q : Γ(Q,⊤) := eQ.hom.app ⊤ t
  have h₀ : eQ.inv.app ⊤ q = t :=
    congrArg (fun g : T ⟶ T => g.app ⊤ t) eQ.hom_inv_id
  have h₁ := actual_native_pullback_top_unit_naturality i eQ.inv q
  rw [h₀] at h₁
  have h₂ := actual_native_pullback_top_unit_comp a i L s
  change ((pullbackComp i a).hom.app L).app ⊤
    (((pullback i).map eQ.inv).app ⊤ (((pullbackPushforwardAdjunction i).unit.app Q).app ⊤ q)) = _
  rw [h₁]
  exact h₂

end
end BiranII.NativePulledLineComposition
