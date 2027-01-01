import BiranIINativeFiniteSchematicUnionLineKernel
import BiranIINativeFiniteSchematicUnionLineAffineEpi
import BiranIINativeBasisShortExact

/-! Paper II Proposition 2.2: genuine native sheaf short exact row
for the actual finite schematic union of one strict and labelled
pairwise-disjoint vertical components. All maps are the literal
closed-pullback adjunction units and differences on the actual seams.
Local affine epimorphy is enough; the global Θ need not be surjective. -/
namespace BiranII.NativeFiniteSchematicUnionLineShortExact
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineFramedRestriction
open BiranII.NativeFiniteSchematicUnionLineRow BiranII.NativeFiniteSchematicUnionLineKernel
open BiranII.NativeFiniteSchematicUnionLineAffineEpi BiranII.NativeBasisShortExact
open BiranII.NativeFiniteSchematicUnionLineSectionsInputs
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_finite_schematic_union_line_shortExact
    {X : Scheme.{u}} {ι : Type w} [Finite ι]
    (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (h : Pairwise (fun i j => J i ⊔ J j = ⊤))
    (hWhole : I ⊓ (⨅ i, J i) = ⊥)
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    ∃ hz : nativeUnionJointMap I J M ≫ nativeUnionDifferenceMap I J M = 0,
      (ShortComplex.mk (nativeUnionJointMap I J M)
        (nativeUnionDifferenceMap I J M) hz).ShortExact := by
  let f := nativeUnionJointMap I J M
  let g := nativeUnionDifferenceMap I J M
  let B := {U : X.affineOpens // ∃ s : Γ(M,U.val),
    ∀ K : X.IdealSheafData, Function.Bijective (actualClosedLineFramedValue K M U s)}
  let D : B → X.Opens := fun U => U.val.val
  have hD : Opens.IsBasis (Set.range D) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro U x hx
    obtain ⟨V,hV,hxV,s,hs⟩ := actual_native_cofinal_closed_frame_inputs M hM U ⟨x,hx⟩
    exact ⟨V.val,⟨⟨V,⟨s,hs⟩⟩,rfl⟩,hxV,hV⟩
  have hI (U : B) : Function.Injective (f.app (D U)) :=
    actual_native_union_joint_app_injective I J h hWhole M hM (D U)
  have hE (U : B) : Function.Exact (f.app (D U)) (g.app (D U)) :=
    actual_native_union_difference_app_exact I J h hWhole M hM (D U)
  have hS (U : B) : Function.Surjective (g.app (D U)) := by
    obtain ⟨s,hs⟩ := U.property
    exact actual_native_union_difference_affine_surjective I J M U.val s hs
  have hz : f ≫ g = 0 := actual_native_basis_comp_zero f g D hD hE
  let S := ShortComplex.mk f g hz
  exact ⟨hz,actual_native_basis_shortExact S D hD hI hE hS⟩

end
end BiranII.NativeFiniteSchematicUnionLineShortExact
