import BiranIINativeGroundWeightedLineCokernel
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! One actual native ground-linear CRT section isomorphism. Preserve
its general finite theorem and give exact sum of component lengths
for fields, without repeating the normalization proof. -/
namespace BiranII.NativeWeightedTupleSectionsFinite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineEvaluationCRT
open BiranII.NativeFiniteWeightedLineEvaluation BiranII.NativeWeightedLineKernel
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

def nativeGroundWeightedTupleSectionsEquiv
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type v} (s : Finset ι) (J : ι → X.IdealSheafData) (n : ι → ℕ)
    (K : X.IdealSheafData) (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥X) ((J b).support : Set ↥X)))
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    Γ(nativePushPullLine K.subschemeι M,⊤) ≃ₗ[k]
      (∀ a : s, Γ(nativePushPullLine (J a.val ^ n a.val).subschemeι M,⊤)) := by
  let L := fun a : s => J a.val ^ n a.val
  obtain ⟨hI,hD⟩ := actual_native_finite_weighted_line_ideal_inputs s J n K hK hd
  let hle : ∀ a : s, K ≤ L a := fun a => hI.le.trans (iInf_le L a)
  let E := nativeClosedLineEvaluationCRTLinearEquiv K L hI hle hD M hM ⊤
  let e : Γ(nativePushPullLine K.subschemeι M,⊤) ≃ₗ[k]
      (∀ a : s, Γ(nativePushPullLine (L a).subschemeι M,⊤)) := {
    toEquiv := E.toEquiv
    map_add' := E.map_add
    map_smul' := by
      intro c x
      change E (c • x) = c • E x
      rw [base_smul_globalSections]
      funext a
      change (E ((baseRingToGlobalSections k X c) • x)) a = c • (E x) a
      rw [base_smul_globalSections]
      exact congrArg (fun y => y a) (E.map_smul (baseRingToGlobalSections k X c) x) }
  exact e

theorem actual_native_weighted_tuple_sections_finite
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type v} (s : Finset ι) (J : ι → X.IdealSheafData) (n : ι → ℕ)
    (K : X.IdealSheafData) (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥X) ((J b).support : Set ↥X)))
    (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (hFinite : ∀ a : s, Module.Finite k Γ(nativePushPullLine (J a.val ^ n a.val).subschemeι M,⊤)) :
    Module.Finite k Γ(nativePushPullLine K.subschemeι M,⊤) := by
  let _ : ∀ a : s, Module.Finite k Γ(nativePushPullLine (J a.val ^ n a.val).subschemeι M,⊤) := hFinite
  exact Module.Finite.equiv (nativeGroundWeightedTupleSectionsEquiv k s J n K hK hd M hM).symm

theorem actual_native_weighted_tuple_sections_exact_length
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type v} (s : Finset ι) (J : ι → X.IdealSheafData) (n : ι → ℕ)
    (K : X.IdealSheafData) (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥X) ((J b).support : Set ↥X)))
    (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (hFinite : ∀ a : s, Module.Finite k Γ(nativePushPullLine (J a.val ^ n a.val).subschemeι M,⊤)) :
    Module.Finite k Γ(nativePushPullLine K.subschemeι M,⊤) ∧
      Module.finrank k Γ(nativePushPullLine K.subschemeι M,⊤) =
        ∑ a : s, Module.finrank k Γ(nativePushPullLine (J a.val ^ n a.val).subschemeι M,⊤) := by
  let _ : ∀ a : s, Module.Finite k Γ(nativePushPullLine (J a.val ^ n a.val).subschemeι M,⊤) := hFinite
  let e := nativeGroundWeightedTupleSectionsEquiv k s J n K hK hd M hM
  exact ⟨Module.Finite.equiv e.symm,e.finrank_eq.trans (Module.finrank_pi_fintype k)⟩
end
end BiranII.NativeWeightedTupleSectionsFinite
