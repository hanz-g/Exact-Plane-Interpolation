import BiranIINativeProperClosedFamilyEuler
import BiranIINativeActualInvertibleCofinalFrames
import BiranIINativeFiniteSchematicUnionLineShortExact
import BiranIINativeSelectedClosedLineLinearEqualizer
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum

/-! II Proposition 2.2 on the actual reduced schematic central union.
The existing original native restriction difference row is used,
with arbitrary positive-dimensional seams. Its sheaf SES and actual
section kernel are kept literal. All component Euler characteristics
come from the actual pullback modules on the actual closed schemes.
Neither cofinal frames nor coherent cohomology finiteness are new
geometric hypotheses. -/
namespace BiranII.NativeProperFiniteUnionMatchingEuler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativeActualInvertibleCofinalFrames BiranII.NativeProperClosedFamilyEuler
open BiranII.NativeClosedLineDiagram BiranII.NativeFiniteSchematicUnionLineRow
open BiranII.NativeFiniteSchematicUnionLineSections BiranII.NativeFiniteSchematicUnionLineShortExact
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.SelectedClosedLineEqualizerCore
open BiranII.NativeFiniteUnionComponentCohomology
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] nativeClosedIdealActualGround


variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type w} [Fintype ι]

/-- The original genuine sheaf short exact sequence and actual matching
kernel, from the schematic union and the genuine invertible line.
Surjectivity is sheaf-level only, not global surjectivity. -/
theorem actual_native_invertible_union_matching_row_kernel
    (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (h : Pairwise (fun i j => J i ⊔ J j = ⊤))
    (hWhole : I ⊓ (⨅ i, J i) = ⊥)
    (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M) :
    (∃ hz : nativeUnionJointMap I J M ≫ nativeUnionDifferenceMap I J M = 0,
      (ShortComplex.mk (nativeUnionJointMap I J M) (nativeUnionDifferenceMap I J M) hz).ShortExact) ∧
    (∃ e : Γ(M,⊤) ≃ₗ[k] LinearMap.ker (nativeSelectedClosedLineDifference k I J M),
      ∀ s : Γ(M,⊤),
        (e s).val.1 = (nativePushPullLineUnit I.subschemeι M).app ⊤ s ∧
        ∀ i,(e s).val.2 i = (nativePushPullLineUnit (J i).subschemeι M).app ⊤ s) := by
  have hF := actual_native_genuine_invertible_hasCofinalFrames M hM
  have hEq : SelectedClosedLineEqualizer I J M :=
    actual_finite_schematic_union_native_line_sections I J h hWhole M hF ⊤
  exact ⟨actual_native_finite_schematic_union_line_shortExact I J h hWhole M hF,
    actual_native_selected_closed_line_linear_equalizer k I J M hEq⟩

/-- Actual central Euler additivity on the original finite closed
union, for any cutoff above which the central line has no contribution.
Finiteness follows from properness and actual invertibility. -/
theorem actual_native_proper_finite_union_euler_of_vanishing
    [IsProper (X ↘ Spec (CommRingCat.of k))]
    (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (h : Pairwise (fun i j => J i ⊔ J j = ⊤))
    (hWhole : I ⊓ (⨅ i, J i) = ⊥)
    (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M)
    (N : ℕ) (hVan : Subsingleton (Cohomology M N)) :
    eulerCharBelow k X M N =
      eulerCharBelow k I.subscheme ((Scheme.Modules.pullback I.subschemeι).obj M) N +
      (∑ i,eulerCharBelow k (J i).subscheme ((Scheme.Modules.pullback (J i).subschemeι).obj M) N) -
      ∑ i,eulerCharBelow k (I ⊔ J i).subscheme
        ((Scheme.Modules.pullback (I ⊔ J i).subschemeι).obj M) N := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := hM
  let _ : M.IsFinitePresentation := inferInstance
  obtain ⟨⟨hz,hS⟩,_⟩ := actual_native_invertible_union_matching_row_kernel k I J h hWhole M hM
  let S := ShortComplex.mk (nativeUnionJointMap I J M) (nativeUnionDifferenceMap I J M) hz
  let A : Option ι → X.IdealSheafData := fun o =>
    match o with
    | none => I
    | some i => J i
  have hA : nativeUnionComponent I J M =
      (fun o => nativePushPullLine (A o).subschemeι M) := by
    funext o
    cases o <;> rfl
  have hFin (d : ℕ) : Module.Finite k (Cohomology S.X₂ d) := by
    change Module.Finite k (Cohomology (∏ᶜ nativeUnionComponent I J M) d)
    rw [hA]
    exact (actual_native_proper_closed_family_product_cohomology k A M d).1
  have hMidE : eulerCharBelow k X S.X₂ N =
      eulerCharBelow k I.subscheme ((Scheme.Modules.pullback I.subschemeι).obj M) N +
      ∑ i,eulerCharBelow k (J i).subscheme ((Scheme.Modules.pullback (J i).subschemeι).obj M) N := by
    change eulerCharBelow k X (∏ᶜ nativeUnionComponent I J M) N = _
    rw [hA]
    calc
      _ = ∑ o : Option ι,eulerCharBelow k (A o).subscheme
          ((Scheme.Modules.pullback (A o).subschemeι).obj M) N :=
        actual_native_proper_closed_family_product_euler k A M N
      _ = _ := by rw [Fintype.sum_option]
  have hSeamE : eulerCharBelow k X S.X₃ N =
      ∑ i,eulerCharBelow k (I ⊔ J i).subscheme
        ((Scheme.Modules.pullback (I ⊔ J i).subschemeι).obj M) N :=
    actual_native_proper_closed_family_product_euler k (fun i => I ⊔ J i) M N
  have hEuler := eulerCharBelow_eq_add k (show S.ShortExact from hS) N
    (fun d _ _ => AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper k M d)
    (fun d _ => hFin d) hVan
  rw [hMidE,hSeamE] at hEuler
  change eulerCharBelow k I.subscheme ((Scheme.Modules.pullback I.subschemeι).obj M) N +
    (∑ i,eulerCharBelow k (J i).subscheme ((Scheme.Modules.pullback (J i).subschemeι).obj M) N) =
    eulerCharBelow k X M N + ∑ i,eulerCharBelow k (I ⊔ J i).subscheme
      ((Scheme.Modules.pullback (I ⊔ J i).subschemeι).obj M) N at hEuler
  linarith

/-- Actual higher vanishing of every original closed restriction on
a projective scheme of bounded dimension, with no assumed closed
cohomology calculation. In particular cutoff three sums the full
Euler characteristic for the central surface and all its components. -/
theorem actual_native_projective_closed_restriction_higher_zero
    [X.IsProjectiveOver k] (A : X.IdealSheafData)
    (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M)
    (q : ℕ) (hDim : topologicalKrullDim X < q) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback A.subschemeι).obj M) q) := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := hM
  let _ : M.IsQuasicoherent := inferInstance
  let _ : ((Scheme.Modules.pullback A.subschemeι).obj M).IsQuasicoherent := inferInstance
  let _ : A.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k A.subschemeι
  have hA : topologicalKrullDim A.subscheme ≤ topologicalKrullDim X :=
    A.subschemeι.isEmbedding.isInducing.topologicalKrullDim_le
  exact AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt k _
    (hA.trans_lt hDim)

/-- Full central-surface Euler formula in the actual projective family
used in Section 2.1. The cutoff at three is justified by the actual
Krull dimension and official projective vanishing. -/
theorem actual_native_projective_finite_union_surface_euler
    [X.IsProjectiveOver k] (hDim : topologicalKrullDim X < 3)
    (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (h : Pairwise (fun i j => J i ⊔ J j = ⊤))
    (hWhole : I ⊓ (⨅ i, J i) = ⊥)
    (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M) :
    (∀ q : ℕ,3 ≤ q → Subsingleton (Cohomology M q)) ∧
    (∀ (A : X.IdealSheafData) (q : ℕ),3 ≤ q →
      Subsingleton (Cohomology ((Scheme.Modules.pullback A.subschemeι).obj M) q)) ∧
    eulerCharBelow k X M 3 =
      eulerCharBelow k I.subscheme ((Scheme.Modules.pullback I.subschemeι).obj M) 3 +
      (∑ i,eulerCharBelow k (J i).subscheme ((Scheme.Modules.pullback (J i).subschemeι).obj M) 3) -
      ∑ i,eulerCharBelow k (I ⊔ J i).subscheme
        ((Scheme.Modules.pullback (I ⊔ J i).subschemeι).obj M) 3 := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := hM
  let _ : M.IsQuasicoherent := inferInstance
  have hVan (q : ℕ) (hq : 3 ≤ q) : Subsingleton (Cohomology M q) :=
    AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt k M
      (hDim.trans_le (by exact_mod_cast hq))
  refine ⟨hVan,fun A q hq => actual_native_projective_closed_restriction_higher_zero k A M hM q
    (hDim.trans_le (by exact_mod_cast hq)),?_⟩
  exact actual_native_proper_finite_union_euler_of_vanishing k I J h hWhole M hM 3 (hVan 3 le_rfl)

end
end BiranII.NativeProperFiniteUnionMatchingEuler
