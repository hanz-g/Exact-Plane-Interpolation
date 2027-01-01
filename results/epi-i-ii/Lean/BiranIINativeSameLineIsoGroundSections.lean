import BiranIINativeIsoGroundGlobalSections

/-! The exact ground section action of the given same d and given
module isomorphism. A rigid telescope isolates the ground instances
and the literal adjunction-unit value from the large original Rees
existential theorem. -/
namespace BiranII.NativeSameLineIsoGroundSections
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_ground_sections_transport_of_same_line_iso
    (k : Type u) [CommRing k] {X0 X1 : Scheme.{u}} (d : X0 ≅ X1)
    (π0 : X0 ⟶ Spec (CommRingCat.of k)) (π1 : X1 ⟶ Spec (CommRingCat.of k))
    (hGround : d.hom ≫ π1 = π0)
    (M0 : X0.Modules) (M1 : X1.Modules)
    (eM : (Scheme.Modules.pullback d.hom).obj M1 ≅ M0) :
    let _ : X0.Over (Spec (CommRingCat.of k)) := ⟨π0⟩
    let _ : X1.Over (Spec (CommRingCat.of k)) := ⟨π1⟩
    ∃ eΓ : Γ(M1,⊤) ≃ₗ[k] Γ(M0,⊤), ∀ s : Γ(M1,⊤),
      eΓ s = eM.hom.app ⊤
        (((pullbackPushforwardAdjunction d.hom).unit.app M1).app ⊤ s) := by
  intro over0 over1
  let _ : X0.Over (Spec (CommRingCat.of k)) := over0
  let _ : X1.Over (Spec (CommRingCat.of k)) := over1
  let _ : d.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  let eΓ := (nativeActualIsoPullbackGroundSections k d M1).trans
    (nativeActualModuleIsoGroundSections k eM)
  exact ⟨eΓ,fun _ => rfl⟩
end
end BiranII.NativeSameLineIsoGroundSections
