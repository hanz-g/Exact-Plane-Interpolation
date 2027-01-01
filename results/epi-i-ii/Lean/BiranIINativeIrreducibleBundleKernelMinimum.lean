import BiranIINativeResidualBundleMapKernel

/-! The actual general point of an arbitrary irreducible algebraic
parameter scheme realizes the minimum of the true residue-field kernel
dimensions. This supplies the geometric open-set step of II Lemma 2.5,
independently of any chosen polynomial chart or actual original big cell. -/
namespace BiranII.NativeIrreducibleBundleKernelMinimum
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open BiranII.NativeResidualBundleMapKernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Any actual chosen point has a nonempty dense open where the
kernel dimension is no larger than at that very point. In particular
an attained optimum on field-valued points stays optimal on those
points in this open, without a separate genericity premise. -/
theorem actual_native_residual_bundle_kernel_open_at
    {X : Scheme.{u}} [IrreducibleSpace X]
    (E F : FiniteLocallyFreeSheaf X) (f : E.obj ⟶ F.obj) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Dense (U : Set X) ∧
      ∀ y ∈ U,nativeResidualKernelDimension f y ≤ nativeResidualKernelDimension f x := by
  have hSemi := actual_native_residual_bundle_kernel_upperSemicontinuous E F f
  let U : X.Opens :=
    ⟨{y | nativeResidualKernelDimension f y < nativeResidualKernelDimension f x + 1},
      upperSemicontinuous_iff_isOpen_preimage.mp hSemi (nativeResidualKernelDimension f x + 1)⟩
  have hx : x ∈ U := Nat.lt_succ_self _
  refine ⟨U,hx,U.isOpen.dense ⟨x,hx⟩,fun y hy => ?_⟩
  exact Nat.le_of_lt_succ hy

/-- The actual minimal kernel dimension is attained on one dense
open, for the same morphism on an arbitrary irreducible scheme. -/
theorem actual_native_residual_bundle_kernel_dense_minimum
    {X : Scheme.{u}} [IrreducibleSpace X]
    (E F : FiniteLocallyFreeSheaf X) (f : E.obj ⟶ F.obj) :
    ∃ (x : X) (U : X.Opens), x ∈ U ∧ Dense (U : Set X) ∧
      (∀ y,nativeResidualKernelDimension f x ≤ nativeResidualKernelDimension f y) ∧
      ∀ y ∈ U,nativeResidualKernelDimension f y = nativeResidualKernelDimension f x := by
  let D := Set.range (nativeResidualKernelDimension f)
  have hD : D.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ⟨nativeResidualKernelDimension f x,⟨x,rfl⟩⟩
  obtain ⟨x,hx⟩ := (Nat.sInf_mem hD : sInf D ∈ D)
  have hMin (y : X) : nativeResidualKernelDimension f x ≤ nativeResidualKernelDimension f y := by
    change nativeResidualKernelDimension f x = sInf D at hx
    rw [hx]
    exact Nat.sInf_le (show nativeResidualKernelDimension f y ∈ D from ⟨y,rfl⟩)
  obtain ⟨U,hxU,hDense,hUpper⟩ := actual_native_residual_bundle_kernel_open_at E F f x
  exact ⟨x,U,hxU,hDense,hMin,fun y hy => le_antisymm (hUpper y hy) (hMin y)⟩

end
end BiranII.NativeIrreducibleBundleKernelMinimum
