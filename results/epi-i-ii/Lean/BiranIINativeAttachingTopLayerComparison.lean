import BiranIINativeSelectedAttachingDefectComparison
import BiranIIActualTauFirstAttachingTopForm

/-! Rigid exact result type for the actual all-section attaching
comparison inside the original dependent marked-family telescope.
Keep the same native restriction; no rank-only replacement. -/
namespace BiranII.NativeAttachingTopLayerComparison
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeClosedLineDiagram
open BiranII.NativeSelectedAttachingDefectComparison BiranII.ActualTauFirstAttachingTopForm
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeAttachingBinaryProjectiveGroundSections BiranII.ProjectiveLabelledHyperplaneMap
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)

set_option linter.dupNamespace false in
def NativeAttachingTopLayerComparison
    {B : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k))
    (D : B.IdealSheafData) (L : B.Modules)
    {ι : Type v} (s : Finset ι) (p : ι → k × k) (n : ι → ℕ) (d : ℕ) : Prop :=
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    ∃ (eB : Γ(L,⊤) ≃ₗ[k] LinearMap.ker
          (atSites (fun a : s => n a.val) (fun a : s => p a.val) (d+1)))
      (eS : Γ(nativePushPullLine D.subschemeι L,⊤) ≃ₗ[k] GL d),
      ∀ t : Γ(L,⊤),
        (eS ((nativePushPullLineUnit D.subschemeι L).app ⊤ t)).val =
          ∑ a : Fin (d+1), MvPolynomial.C ((eB t).val (Fin.last d) a) *
            (MvPolynomial.X (retainedAxis 0) ^ a.val *
              MvPolynomial.X (retainedAxis 1) ^ a.rev.val)

/-- The exact target coefficient equivalence induced by the given actual
closed line iso and the actual canonical projective line map. -/
def nativeAttachingPulledLineCoefficientIso
    {B : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k))
    (D : B.IdealSheafData) (L : B.Modules) (d : ℕ)
    (eR : D.subscheme ≅ Proj GL)
    (hR : eR.hom ≫ Proj.toSpecCoeff (R := k) GL = D.subschemeι ≫ rB)
    (eTrace : (pullback D.subschemeι).obj L ≅
      (pullback eR.hom).obj (Proj.twistingSheaf GL (d : ℤ))) :
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    Γ(nativePushPullLine D.subschemeι L,⊤) ≃ₗ[k] GL d := by
  intro overB
  let _ : B.Over (Spec (CommRingCat.of k)) := overB
  let iR := D.subschemeι
  let _ : D.subscheme.Over (Spec (CommRingCat.of k)) := ⟨iR ≫ rB⟩
  let _ : iR.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : (Proj GL).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) GL⟩
  let _ : eR.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hR⟩
  let T := Proj.twistingSheaf GL (d : ℤ)
  let e₀ := nativeActualPushforwardGlobalSectionsEquiv k iR ((pullback iR).obj L)
  let e₁ := nativeActualModuleIsoGroundSections k eTrace
  let e₂ := (nativeActualIsoPullbackGroundSections k eR T).symm
  let e₃ := (actualNativeAttachingHomogeneousGroundSections k d).symm
  exact e₀.trans (e₁.trans (e₂.trans e₃))

/-- Stronger result retaining the actual sheaf comparison and the
canonical projective map, not merely an arbitrary linear target iso. -/
def NativeCanonicalAttachingTopLayerComparison
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E) (w : E ⟶ Proj GP)
    (D : B.IdealSheafData) (L : B.Modules)
    {ι : Type v} (s : Finset ι) (p : ι → k × k) (n : ι → ℕ) (d : ℕ) : Prop :=
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    ∃ (eR : D.subscheme ≅ Proj GL)
      (hR : eR.hom ≫ Proj.toSpecCoeff (R := k) GL = D.subschemeι ≫ rB)
      (eTrace : (pullback D.subschemeι).obj L ≅
        (pullback eR.hom).obj (Proj.twistingSheaf GL (d : ℤ)))
      (eB : Γ(L,⊤) ≃ₗ[k] LinearMap.ker
        (atSites (fun a : s => n a.val) (fun a : s => p a.val) (d+1))),
      eR.hom ≫ projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)) =
        (D.subschemeι ≫ b) ≫ w ∧
      ∀ t : Γ(L,⊤),
        (nativeAttachingPulledLineCoefficientIso k rB D L d eR hR eTrace
          ((nativePushPullLineUnit D.subschemeι L).app ⊤ t)).val =
            ∑ a : Fin (d+1), MvPolynomial.C ((eB t).val (Fin.last d) a) *
              (MvPolynomial.X (retainedAxis 0) ^ a.val *
                MvPolynomial.X (retainedAxis 1) ^ a.rev.val)

theorem actual_native_canonical_attaching_top_layer_forget
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E) (w : E ⟶ Proj GP)
    (D : B.IdealSheafData) (L : B.Modules)
    {ι : Type v} (s : Finset ι) (p : ι → k × k) (n : ι → ℕ) (d : ℕ)
    (h : NativeCanonicalAttachingTopLayerComparison k rB b w D L s p n d) :
    NativeAttachingTopLayerComparison k rB D L s p n d := by
  unfold NativeCanonicalAttachingTopLayerComparison at h
  obtain ⟨eR,hR,eTrace,eB,_hRead,hVal⟩ := h
  exact ⟨eB,nativeAttachingPulledLineCoefficientIso k rB D L d eR hR eTrace,hVal⟩

theorem native_attaching_defect_ambient_readback
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E) (w : E ⟶ Proj GP)
    (H D : B.IdealSheafData) (L : B.Modules)
    {ι : Type v} (s : Finset ι) (p : ι → k × k) (n : ι → ℕ) (d : ℕ) (P : Prop)
    (h : NativeAttachingJetDefectComparison k rB b w H D L s p n d P) : P := by
  unfold NativeAttachingJetDefectComparison at h
  exact h.1

end
end BiranII.NativeAttachingTopLayerComparison
