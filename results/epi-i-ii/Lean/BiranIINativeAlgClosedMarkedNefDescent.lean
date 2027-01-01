import BiranIINativeAlgClosedClosedIdealFieldExtension
import BiranIINativeClosedCurveKernelDegree

/-! Descend the actual same marked all-curve nef and strict detector
from an algebraically closed field extension, without assuming that a
target test curve is smooth or geometrically integral. Every target
closed integral curve is its actual native kernel ideal. The actual
comap ideal has an integral one-dimensional proper closed scheme,
and its native degree agrees with the original for every real class.
Each labelled primitive exceptional line is handled individually. -/
namespace BiranII.NativeAlgClosedMarkedNefDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback BiranII.NativeClosedCurveKernelDegree
open BiranII.NativeAlgClosedClosedIdealFieldExtension
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u w w'

theorem actual_native_algclosed_marked_nef_descent
    (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    {Z ZK : Scheme.{u}} (s : Z ⟶ Spec (CommRingCat.of k)) [IsProper s]
    (sK : ZK ⟶ Spec (CommRingCat.of K)) (g : ZK ⟶ Z)
    (H : IsPullback g sK s (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {ι : Type w} {Marks : ι → Type w'} (n : (Σ i, Marks i) → ℝ)
    (D : NativeRealPic Z) (DK : NativeRealPic ZK)
    (hClass : nativeRealPicPullback g D = DK)
    (E : (Σ i, Marks i) → LineBundleClass Z) (EK : (Σ i, Marks i) → LineBundleClass ZK)
    (hE : ∀ a, LineBundleClass.pullback g (E a) = EK a)
    (OldStrict : Prop) (InnerStrict : ι → Prop) :
    (∀ {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of K))
      [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
      (f : C ⟶ ZK) [IsClosedImmersion f],
      f ≫ sK = p → topologicalKrullDim C = 1 →
      letI : C.Over (Spec (CommRingCat.of K)) := ⟨p⟩
      letI : IsProper (C ↘ Spec (CommRingCat.of K)) := inferInstanceAs (IsProper p)
      letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of K)) :=
        inferInstanceAs (RelativeDimensionLE 1 p)
      0 ≤ nativeRealCurveDegree K f DK ∧
      (OldStrict → (∀ a, 0 < n a) → 0 < nativeRealCurveDegree K f DK) ∧
      ∀ i : ι, InnerStrict i → nativeRealCurveDegree K f DK = 0 →
        ∀ a : Marks i, nativeRealCurveDegree K f
          ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (EK ⟨i,a⟩)) = 0) →
    ∀ {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of k))
      [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
      (f : C ⟶ Z) [IsClosedImmersion f],
      f ≫ s = p → topologicalKrullDim C = 1 →
      letI : C.Over (Spec (CommRingCat.of k)) := ⟨p⟩
      letI : IsProper (C ↘ Spec (CommRingCat.of k)) := inferInstanceAs (IsProper p)
      letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k)) :=
        inferInstanceAs (RelativeDimensionLE 1 p)
      0 ≤ nativeRealCurveDegree k f D ∧
      (OldStrict → (∀ a, 0 < n a) → 0 < nativeRealCurveDegree k f D) ∧
      ∀ i : ι, InnerStrict i → nativeRealCurveDegree k f D = 0 →
        ∀ a : Marks i, nativeRealCurveDegree k f
          ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (E ⟨i,a⟩)) = 0 := by
  classical
  intro hNefK C p hIntC hPC hDC f hClosed hf hDim
  let J := f.ker
  let pJ := J.subschemeι ≫ s
  let I := J.comap g
  let pI := I.subschemeι ≫ sK
  obtain ⟨hIntJ,hPJ,hDJ,hDimJ,hKernel⟩ :=
    actual_native_closed_curve_kernel_degree k p s hDim f hf
  let _ : IsIntegral J.subscheme := hIntJ
  obtain ⟨hIntI,hPI,hDI,hDimI,hExt⟩ :=
    actual_native_algclosed_closed_ideal_field_extension k K s sK g H J hDimJ
  let _ : IsIntegral I.subscheme := hIntI
  let _ : IsProper pI := hPI
  let _ : RelativeDimensionLE 1 pI := hDI
  let _ : C.Over (Spec (CommRingCat.of k)) := ⟨p⟩
  let _ : J.subscheme.Over (Spec (CommRingCat.of k)) := ⟨pJ⟩
  let _ : I.subscheme.Over (Spec (CommRingCat.of K)) := ⟨pI⟩
  let _ : IsProper (C ↘ Spec (CommRingCat.of k)) := hPC
  let _ : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k)) := hDC
  let _ : IsProper (J.subscheme ↘ Spec (CommRingCat.of k)) := hPJ
  let _ : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of k)) := hDJ
  let _ : IsProper (I.subscheme ↘ Spec (CommRingCat.of K)) := hPI
  let _ : RelativeDimensionLE 1 (I.subscheme ↘ Spec (CommRingCat.of K)) := hDI
  have hCmp (A : NativeRealPic Z) (AK : NativeRealPic ZK)
      (hA : nativeRealPicPullback g A = AK) :
      nativeRealCurveDegree k f A = nativeRealCurveDegree K I.subschemeι AK := by
    calc
      _ = nativeRealCurveDegree k J.subschemeι A := hKernel A
      _ = nativeRealCurveDegree K (I.subschemeι ≫ g) A := (hExt A).symm
      _ = nativeRealCurveDegree K I.subschemeι (nativeRealPicPullback g A) :=
        (actual_native_real_curve_degree_pullback K I.subschemeι g A).symm
      _ = _ := congrArg (nativeRealCurveDegree K I.subschemeι) hA
  have hDCompare := hCmp D DK hClass
  have hPrimitive (a : Σ i, Marks i) :
      nativeRealCurveDegree k f ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (E a)) =
        nativeRealCurveDegree K I.subschemeι ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (EK a)) := by
    apply hCmp
    simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
      Scheme.Hom.picardPullbackLinearMap_ofMul,hE a]
  obtain ⟨hN,hS,hZ⟩ := hNefK pI I.subschemeι rfl hDimI
  refine ⟨hDCompare.symm ▸ hN, ?_, ?_⟩
  · intro hO hn
    exact hDCompare.symm ▸ (hS hO hn)
  · intro i hi h0 a
    exact (hPrimitive ⟨i,a⟩).trans (hZ i hi (hDCompare.symm.trans h0) a)

end
end BiranII.NativeAlgClosedMarkedNefDescent
