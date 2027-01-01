import BiranIINativeIrreducibleBundleKernelMinimum
import BiranIINativeFieldPointBundleKernel

/-! In the algebraic-family clause of II Lemma 2.5 the chosen optimum
is a genuine ground-field point, not an unspecified scheme point.
On any irreducible parameter scheme the actual kernel is upper
semicontinuous on the same field-valued points, via the literal
moduleSpecΓ pullback map and its actual residual kernel. -/
namespace BiranII.NativeFieldPointBundleKernelOpen
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open BiranII.NativeResidualBundleMapKernel
open BiranII.NativeIrreducibleBundleKernelMinimum
open BiranII.NativeFieldPointBundleKernel
set_option autoImplicit false
noncomputable section
universe u

/-- There is one dense open through the actual chosen field point
on which each actual field-point linear test has no larger kernel. -/
theorem actual_native_field_point_bundle_kernel_open_at
    {R : CommRingCat.{u}} (hR : IsField R) {X : Scheme.{u}} [IrreducibleSpace X]
    (E F : FiniteLocallyFreeSheaf X) (f : E.obj ⟶ F.obj)
    (q₀ : Spec R ⟶ X) (y₀ : Spec R) :
    ∃ U : X.Opens, q₀ y₀ ∈ U ∧ Dense (U : Set X) ∧
      ∀ (q : Spec R ⟶ X) (y : Spec R), q y ∈ U →
        nativeFieldPointKernelDimension f q ≤ nativeFieldPointKernelDimension f q₀ := by
  obtain ⟨U,hU,hDense,hUpper⟩ :=
    actual_native_residual_bundle_kernel_open_at E F f (q₀ y₀)
  refine ⟨U,hU,hDense,fun q y hy => ?_⟩
  calc
    nativeFieldPointKernelDimension f q =
        nativeResidualKernelDimension f (q y) :=
      actual_native_field_point_bundle_kernel_dimension hR E F f q y
    _ ≤ nativeResidualKernelDimension f (q₀ y₀) := hUpper _ hy
    _ = nativeFieldPointKernelDimension f q₀ :=
      (actual_native_field_point_bundle_kernel_dimension hR E F f q₀ y₀).symm

/-- The actual minimum among genuine sections over the ground field
is attained on a dense open through a section that realizes it.
This is a ground-section minimum, even when not every scheme point
is rational. No assertion of descent of a scheme-generic point. -/
theorem actual_native_ground_section_bundle_kernel_dense_minimum
    {R : CommRingCat.{u}} (hR : IsField R) {X : Scheme.{u}} [IrreducibleSpace X]
    (p : X ⟶ Spec R) (E F : FiniteLocallyFreeSheaf X) (f : E.obj ⟶ F.obj)
    (qInit : Spec R ⟶ X) (hInit : qInit ≫ p = 𝟙 (Spec R)) :
    ∃ (q₀ : Spec R ⟶ X) (y₀ : Spec R) (U : X.Opens),
      q₀ ≫ p = 𝟙 (Spec R) ∧ q₀ y₀ ∈ U ∧ Dense (U : Set X) ∧
      (∀ q : Spec R ⟶ X, q ≫ p = 𝟙 (Spec R) →
        nativeFieldPointKernelDimension f q₀ ≤ nativeFieldPointKernelDimension f q) ∧
      ∀ (q : Spec R ⟶ X) (y : Spec R), q ≫ p = 𝟙 (Spec R) → q y ∈ U →
        nativeFieldPointKernelDimension f q = nativeFieldPointKernelDimension f q₀ := by
  let D := Set.range (fun q : {q : Spec R ⟶ X // q ≫ p = 𝟙 (Spec R)} =>
    nativeFieldPointKernelDimension f q.val)
  have hD : D.Nonempty :=
    ⟨nativeFieldPointKernelDimension f qInit,⟨⟨qInit,hInit⟩,rfl⟩⟩
  obtain ⟨q₀,h₀⟩ := (Nat.sInf_mem hD : sInf D ∈ D)
  have hMin (q : Spec R ⟶ X) (hq : q ≫ p = 𝟙 (Spec R)) :
      nativeFieldPointKernelDimension f q₀.val ≤ nativeFieldPointKernelDimension f q := by
    change nativeFieldPointKernelDimension f q₀.val = sInf D at h₀
    rw [h₀]
    exact Nat.sInf_le (show nativeFieldPointKernelDimension f q ∈ D from ⟨⟨q,hq⟩,rfl⟩)
  have hY : Nonempty (Spec R) := by
    let _ : Field R := hR.toField
    exact (inferInstance : Nonempty (PrimeSpectrum R))
  obtain ⟨y₀⟩ := hY
  obtain ⟨U,hU,hDense,hUpper⟩ :=
    actual_native_field_point_bundle_kernel_open_at hR E F f q₀.val y₀
  exact ⟨q₀.val,y₀,U,q₀.property,hU,hDense,hMin,
    fun q y hq hy => le_antisymm (hUpper q y hy) (hMin q hq)⟩

end
end BiranII.NativeFieldPointBundleKernelOpen
