import BiranIINativeAttachingBinaryProjectiveGroundSections
import BiranIINativeSelectedAttachingHyperplanePullback
import BiranIINativeClosedLineDiagram

/-! Actual target of the native attaching restriction map is the
native Γ on that same closed subscheme. Its ground action is the
one induced by the actual original k projection. Thus the literal
positive O(n) trace on the canonical P¹ has target dimension n+1. -/
namespace BiranII.NativeSelectedAttachingTargetFinrank
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSelectedAttachingHyperplanePullback BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.NativeAttachingBinaryProjectiveGroundSections
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)
local notation "jL" => (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)))

theorem actual_native_selected_attaching_target_finrank
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (rE : E ⟶ Spec (CommRingCat.of k))
    (b : B ⟶ E) (w : E ⟶ Proj GP)
    (hB : b ≫ rE = rB) (hGround : w ≫ Proj.toSpecCoeff (R := k) GP = rE)
    (D : B.IdealSheafData) (L : B.Modules) (n : ℕ) (eR : D.subscheme ≅ Proj GL)
    (hRead : eR.hom ≫ jL = (D.subschemeι ≫ b) ≫ w)
    (eTrace : (pullback D.subschemeι).obj L ≅ (pullback eR.hom).obj (Proj.twistingSheaf GL (n : ℤ))) :
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    Module.finrank k Γ(nativePushPullLine D.subschemeι L,⊤) = n+1 := by
  intro overB
  let _ : B.Over (Spec (CommRingCat.of k)) := overB
  let iR := D.subschemeι
  let Rline := Proj GL
  let _ : D.subscheme.Over (Spec (CommRingCat.of k)) := ⟨iR ≫ rB⟩
  let _ : iR.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : Rline.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) GL⟩
  have he : eR.hom ≫ Proj.toSpecCoeff (R := k) GL = iR ≫ rB := calc
    _ = eR.hom ≫ (jL ≫ Proj.toSpecCoeff (R := k) GP) :=
      congrArg (eR.hom ≫ ·) (actual_native_attaching_hyperplane_ground k).symm
    _ = (eR.hom ≫ jL) ≫ Proj.toSpecCoeff (R := k) GP := (Category.assoc _ _ _).symm
    _ = ((iR ≫ b) ≫ w) ≫ Proj.toSpecCoeff (R := k) GP :=
      congrArg (· ≫ Proj.toSpecCoeff (R := k) GP) hRead
    _ = _ := by rw [Category.assoc,hGround,Category.assoc,hB]
  let _ : eR.hom.IsOver (Spec (CommRingCat.of k)) := ⟨he⟩
  let T := Proj.twistingSheaf GL (n : ℤ)
  let e₀ := nativeActualPushforwardGlobalSectionsEquiv k iR ((pullback iR).obj L)
  let e₁ := nativeActualModuleIsoGroundSections k eTrace
  let e₂ := (nativeActualIsoPullbackGroundSections k eR T).symm
  exact (e₀.trans (e₁.trans e₂)).finrank_eq.trans
    (actual_native_attaching_projective_sections_finrank k n)

end
end BiranII.NativeSelectedAttachingTargetFinrank
