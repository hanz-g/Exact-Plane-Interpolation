import BiranIIActualOriginalMarkedStageCanonicalOffCenter
import BiranIIActualOriginalMarkedStageExceptionalSpanOfOffCenter
import BiranIIActualOriginalMarkedStageExceptionalCanonicalPairing
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear

/-! Actual canonical class formula for the original finite marked
blowup of a smooth integral projective surface. The actual top-form
ratio is trivial on the literal off-centre open, so Picard excision
gives integral exceptional coefficients on exactly the same marks.
Native genus-zero adjunction and the actual primitive Gram make each
coefficient one. This route has no global image-ideal hypothesis. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_original_marked_stage_canonical_class
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type w} [Fintype ι] (m : ι → (Spec (.of k) ⟶ Y))
    (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) :=
      inferInstanceAs (SmoothOfRelativeDimension 2 π)
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) :=
      smooth_marks π m hbase distinct
    ∃ hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier,
      mk (X.canonicalBundle k 2) =
        LineBundleClass.pullback β (mk (Y.canonicalBundle k 2)) *
          ∏ i, (mk (hCart i).toInvertibleSheaf)⁻¹ := by
  classical
  intro I X β ovY ovX smY smX
  let _ : Y.Over (Spec (.of k)) := ovY
  let _ : X.Over (Spec (.of k)) := ovX
  let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) := smY
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := smX
  let _ : SmoothOfRelativeDimension 2 (β ≫ π) := smooth_marks π m hbase distinct
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  let _ : Smooth (β ≫ π) := SmoothOfRelativeDimension.smooth 2 _
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : β.IsOver (Spec (.of k)) := ⟨rfl⟩
  let _ : Y.IsProjectiveOver k := hProj
  let _ : X.IsProjectiveOver k := I.isProjectiveOver_blowup k
  let _ : IsNoetherian X := isNoetherian_of_finiteType (β ≫ π)
  have hOff : (I.support.compl : Set ↥Y).Nonempty :=
    actual_original_surface_off_finite_marks_nonempty π m hbase distinct
  have hSupp : I.support ≠ ⊤ := by
    intro h
    obtain ⟨y,hy⟩ := hOff
    change y ∉ I.support at hy
    exact hy ((congrArg (fun U : Closeds Y => y ∈ U) h).mpr
      (show y ∈ (⊤ : Closeds Y) from Set.mem_univ y))
  let _ : IsIntegral X := I.isIntegral_blowup hSupp
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := fun x => by
    let _ := isRegularLocalRing_stalk_of_smooth (β ≫ π) x
    infer_instance
  have hDim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (β ≫ π) (n := 2)).le
  let KX := mk (X.canonicalBundle k 2)
  let KY := mk (Y.canonicalBundle k 2)
  let C := KX * (LineBundleClass.pullback β KY)⁻¹
  let V : X.Opens := (I.comap β).support.compl
  have hC : LineBundleClass.pullback V.ι C = 1 :=
    actual_original_marked_stage_canonical_off_center π m hbase distinct
  obtain ⟨hCart,v,hv⟩ :=
    actual_original_marked_stage_exceptional_span_of_off_center π m hbase distinct C hC
  let E (i : ι) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
  have hK : KX = LineBundleClass.pullback β KY * ∏ i, E i ^ v i := by
    calc
      KX = LineBundleClass.pullback β KY * C := by simp [C,mul_left_comm]
      _ = _ := by rw [hv]
  obtain ⟨hCartG,hGram⟩ := actual_original_marked_stage_primitive_gram π m hbase distinct
  have hCG : hCartG = hCart := Subsingleton.elim _ _
  subst hCartG
  obtain ⟨_hPB,hCross,hDiag,hOther⟩ := hGram
  obtain ⟨hCartK,hPair⟩ :=
    actual_original_marked_stage_exceptional_canonical_pairing π hProj m hbase distinct
  have hCK : hCartK = hCart := Subsingleton.elim _ _
  subst hCartK
  have hOrth (j : ι) :
      classIntersectionNumber k X (E j) (LineBundleClass.pullback β KY) = 0 :=
    (classIntersectionNumber_comm (k := k) (E j) (LineBundleClass.pullback β KY)).trans
      (hCross KY j)
  have hProd (j : ι) (s : Finset ι) :
      classIntersectionNumber k X (E j) (∏ i ∈ s, E i ^ v i) =
        ∑ i ∈ s, v i * classIntersectionNumber k X (E j) (E i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,
        classIntersectionNumber_mul_right k hDim,classIntersectionNumber_zpow_right k hDim,ih]
  have hEval (j : ι) : classIntersectionNumber k X (E j) KX = -v j := by
    rw [hK,classIntersectionNumber_mul_right k hDim,hOrth,zero_add,hProd,
      Finset.sum_eq_single j]
    · rw [show classIntersectionNumber k X (E j) (E j) = -1 from hDiag j]
      ring
    · intro i _ hij
      rw [show classIntersectionNumber k X (E j) (E i) = 0 from hOther j i hij.symm,mul_zero]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  have hvOne (j : ι) : v j = 1 := by
    have h := hEval j
    have hJ : classIntersectionNumber k X (E j) KX = -1 := hPair j
    omega
  refine ⟨hCart,?_⟩
  change KX = LineBundleClass.pullback β KY * ∏ i, E i
  simpa only [hvOne,zpow_one] using hK

end
end BiranII.JointOrdinary
