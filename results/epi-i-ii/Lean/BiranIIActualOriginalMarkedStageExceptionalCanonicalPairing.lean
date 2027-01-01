import BiranIIActualOriginalMarkedStageExceptionalProjectiveLine
import BiranIIActualOriginalMarkedStagePrimitiveGram
import BiranIIProjectiveRees
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Adjunction
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic

/-! The actual native canonical determinant has intersection -1 with
each original newly marked exceptional prime. The literal Cartier
exceptional subscheme is smooth, geometrically connected, and genus
zero by its actual over-field projective-line isomorphism. Native
adjunction uses that exact ideal and the already proved native Gram. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_original_marked_stage_exceptional_canonical_pairing
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type w} [Fintype ι] (m : ι → (Spec (.of k) ⟶ Y))
    (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) :=
      smooth_marks π m hbase distinct
    ∃ hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier,
      ∀ j, classIntersectionNumber k X (mk (hCart j).toInvertibleSheaf)⁻¹
        (mk (X.canonicalBundle k 2)) = -1 := by
  classical
  intro I X β ovX smX
  let _ : Y.Over (Spec (.of k)) := ⟨π⟩
  let _ : X.Over (Spec (.of k)) := ovX
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := smX
  let _ : SmoothOfRelativeDimension 2 (β ≫ π) := smooth_marks π m hbase distinct
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : β.IsOver (Spec (.of k)) := ⟨rfl⟩
  let _ : Y.IsProjectiveOver k := hProj
  let _ : X.IsProjectiveOver k := I.isProjectiveOver_blowup k
  let _ : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  obtain ⟨hCart,hPair⟩ := actual_original_marked_stage_primitive_gram π m hbase distinct
  refine ⟨hCart,?_⟩
  intro j
  let J : X.IdealSheafData := (m j).ker.comap β
  let E : LineBundleClass X := (mk (hCart j).toInvertibleSheaf)⁻¹
  obtain ⟨_hCart',e,hE⟩ :=
    actual_original_marked_stage_exceptional_projective_line π m hbase distinct j
  let _ : e.hom.IsOver (Spec (.of k)) := ⟨hE⟩
  let _ : SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of k)) :=
    e.smoothOfRelativeDimension_one_of_projectiveLine
  let _ : GeometricallyConnected (J.subscheme ↘ Spec (.of k)) :=
    e.geometricallyConnected_of_projectiveLine
  let _ : J.subscheme.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k J.subschemeι
  let _ : Module.Finite k (Cohomology (InvertibleSheaf.trivial J.subscheme).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProjectiveOver k (InvertibleSheaf.trivial J.subscheme).obj 1
  have hGenus : J.subscheme.genus k = 0 :=
    (genus_eq_of_isIso (k := k) e.hom).trans (projectiveLine.genus_eq_zero k)
  let ω := FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X)
  have hω : mk (X.canonicalBundle k 2) = mk ω := by
    apply mk_eq_mk_iff.mpr
    exact ⟨differentialFormsIsoDet k X 2⟩
  have hSelf : classIntersectionNumber k X E E = -1 := hPair.2.2.1 j
  have hAdj := (hCart j).two_mul_genus_sub_two_eq_classIntersectionNumber (k := k)
  change 2*(J.subscheme.genus k:ℤ)-2 =
    classIntersectionNumber k X E E + classIntersectionNumber k X E (mk ω) at hAdj
  rw [hGenus,hSelf] at hAdj
  change classIntersectionNumber k X E (mk (X.canonicalBundle k 2)) = -1
  rw [hω]
  omega

end
end BiranII.JointOrdinary
