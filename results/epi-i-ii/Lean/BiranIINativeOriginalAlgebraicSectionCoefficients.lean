import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Free

/-! Original Prop 2.1 finite descent: actual finite family of global
sections on the literal algebraic field extension of the ORIGINAL
proper scheme uses coefficients in ONE finite intermediate field,
with respect to pullbacks of actual global sections of the original
line. No finite rank or descent of sections is assumed. -/
namespace BiranII.NativeOriginalAlgebraicSectionCoefficients
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_algebraic_section_coefficients
    (F K : Type u) [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of F))]
    [IsProper (X ↘ Spec (CommRingCat.of F))]
    (L : InvertibleSheaf X) (m : ℕ)
    (s : Fin m → Γ((Scheme.Modules.pullback
      (pullback.fst (X ↘ Spec (CommRingCat.of F))
        (Spec.map (CommRingCat.ofHom (algebraMap F K))))).obj L.obj,⊤)) :
    let r := X ↘ Spec (CommRingCat.of F)
    let a := Spec.map (CommRingCat.ofHom (algebraMap F K))
    let Y := pullback r a
    let f := pullback.fst r a
    letI : Y.Over (Spec (CommRingCat.of K)) := ⟨pullback.snd r a⟩
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ (d : ℕ) (b : Fin d → Γ(L.obj,⊤)) (c : Fin m → Fin d → E),
        ∀ i, s i = ∑ j, (c i j : K) •
          f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (b j) := by
  intro r a Y f
  let _ : Y.Over (Spec (CommRingCat.of K)) := ⟨pullback.snd r a⟩
  let _ : IsProper r := inferInstanceAs (IsProper (X ↘ Spec (CommRingCat.of F)))
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace r
  let _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated r
  let _ : L.obj.IsFinitePresentation := inferInstance
  let _ := AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper F L.obj 0
  let h0 := cohomologyZeroBaseLinearEquiv F X L.obj
  let _ : FiniteDimensional F Γ(L.obj,⊤) :=
    FiniteDimensional.of_surjective h0.toLinearMap h0.surjective
  let d := Module.finrank F Γ(L.obj,⊤)
  let b : Module.Basis (Fin d) F Γ(L.obj,⊤) := Module.finBasis F _
  have H : IsPullback f (Y ↘ Spec (CommRingCat.of K)) (X ↘ Spec (CommRingCat.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))) := IsPullback.of_hasPullback r a
  let B := globalSectionsBaseChangeLinearEquiv H L.obj (bijective_cohomologyBaseChange_zero H L.obj)
  let bK : Module.Basis (Fin d) K Γ((Scheme.Modules.pullback f).obj L.obj,⊤) :=
    (b.baseChange K).map B
  have hRead (j : Fin d) : bK j =
      f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (b j) := by
    change B ((b.baseChange K) j) = _
    rw [Module.Basis.baseChange_apply]
    exact (globalSectionsBaseChangeLinearEquiv_one_tmul H L.obj _ (b j)).trans
      (f.pullbackSectionsLE_top L.obj (b j)).symm
  let c₀ (i : Fin m) (j : Fin d) : K := bK.repr (s i) j
  classical
  let t : Finset K := Finset.univ.image fun z : Fin m × Fin d => c₀ z.1 z.2
  let E := IntermediateField.adjoin F (t : Set K)
  have hMem (i : Fin m) (j : Fin d) : c₀ i j ∈ E :=
    IntermediateField.subset_adjoin F (t : Set K)
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
  let c (i : Fin m) (j : Fin d) : E := ⟨c₀ i j,hMem i j⟩
  let _ : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (S := (t : Set K))
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  refine ⟨E,inferInstance,d,b,c,fun i => ?_⟩
  calc
    s i = ∑ j : Fin d, bK.repr (s i) j • bK j := (bK.sum_repr (s i)).symm
    _ = ∑ j : Fin d, (c i j : K) •
          f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (b j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun y : Γ((Scheme.Modules.pullback f).obj L.obj,⊤) =>
        c₀ i j • y) (hRead j)

end
end BiranII.NativeOriginalAlgebraicSectionCoefficients
