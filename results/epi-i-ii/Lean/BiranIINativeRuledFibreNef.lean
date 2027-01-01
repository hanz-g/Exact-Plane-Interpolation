import BiranIINativeRuledTotalFibre
import BiranIINativeRuledTotalIntersection
import BiranIINativeProjectiveLineRulingFibres
import BiranIINativeRealLineSectionIntersection

/-! The actual total fibre is nef on every native marked ruled
surface. For each prime curve, one of two disjoint actual total
Cartier fibres omits its generic point. The restricted Cartier
ideal is effective, so the genuine Chow degree is nonnegative. -/
namespace BiranII.NativeRuledFibreNef
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeRuledMarkedTower
open BiranII.NativeRuledTotalTransformEuler BiranII.NativeRuledTotalIntersection
open BiranII.NativeRuledTotalFibre BiranII.NativeProjectiveLineRulingFibres
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

private theorem actual_cartier_away_prime_nonnegative
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z)]
    (hdim : topologicalKrullDim X ≤ 2) (A : X.IdealSheafData)
    (hA : A.IsEffectiveCartier) (η : CodimensionOnePoint X)
    (hAway : (η:X) ∉ A.support) :
    0 ≤ classIntersectionNumber k X (primeDivisorClass η) (mk hA.toInvertibleSheaf)⁻¹ := by
  let K := vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X)
  let C := K.subscheme
  let ιC := K.subschemeι
  have hCdim : topologicalKrullDim
      (vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X)).subscheme ≤ 1 := by
    rw [← topologicalKrullDim_range_of_isPreimmersion (vanishingIdeal _).subschemeι,
      range_subschemeι,coe_support_vanishingIdeal]
    refine TauCeti.topologicalKrullDim_closure_singleton_le_of_not_isMax (d := 1) ?_ ?_
    · intro z
      exact WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim z).trans hdim)
    · exact Order.coheight_ne_zero.mp (by simp [η.property])
  let _ : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hCdim
  have _ := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k hCdim
  have hCI : (A.comap ιC).IsEffectiveCartier :=
    hA.comap_subschemeι_vanishingIdeal_closure_singleton hAway
  rw [classIntersectionNumber_primeDivisorClass_left k hdim]
  exact LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_nonneg k ιC hA hCI

theorem actual_native_ruled_total_fibre_nef
    {k : Type u} [Field k] {h : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    {T : NativeRuledTower k h X π f r}
    {S F : LineBundleClass X} {E : Fin r → LineBundleClass X}
    (hRoster : NativeRuledTotalTransformRoster k h s hs T S F E)
    (hPrior : NativeRuledTotalEulerInput k h π S F E) (hDom : IsDominant f) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    ∃ (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z))
      (hdim : topologicalKrullDim X ≤ 2),
      let _ : IsIntegral X := hInt
      let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := hFact
      ∀ η : CodimensionOnePoint X,
        0 ≤ classIntersectionNumber k X F (primeDivisorClass η) ∧
        0 ≤ (classIntersectionForm k hdim).baseChange ℝ
          ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul F) ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) := by
  classical
  intro ov
  let _ : X.Over (Spec (.of k)) := ov
  obtain ⟨hFact,hDim⟩ := actual_native_ruled_total_factorial_dimension π S F E hPrior
  unfold NativeRuledTotalEulerInput at hPrior
  obtain ⟨hInt,hProper,hSmooth,hProj,_hEuler⟩ := hPrior
  let _ : IsIntegral X := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : X.IsProjectiveOver k := hProj
  have hNoeth : AlgebraicGeometry.IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := hFact
  let _ : IsDominant f := hDom
  let hd : topologicalKrullDim X ≤ 2 := hDim.le
  let I := (nativeRulingZeroSection k).ker.comap f
  let J := (projectiveLine.infinitySection k).ker.comap f
  obtain ⟨hI,hJ,hSep,⟨eI⟩,⟨eJ⟩,_hSame⟩ :=
    actual_native_projective_line_two_ruling_fibres k f
  have hF := actual_native_ruled_total_fibre_class s hs hRoster
  let Q : InvertibleSheaf (projectiveLine k) :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (-1),
      inferInstance⟩
  let M := (InvertibleSheaf.pullback f).obj Q
  have hQ : mk Q = (projectiveLine.twistingSheafClass k 1)^(-1:ℤ) :=
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow k (-1)
  have hM : mk M = F^(-1:ℤ) := by
    change mk ((InvertibleSheaf.pullback f).obj Q) = F^(-1:ℤ)
    rw [←pullback_mk,hQ,pullback_zpow,←hF]
  have hIClass : mk hI.toInvertibleSheaf = mk M :=
    mk_eq_mk_iff.mpr ⟨eqToIso hI.toInvertibleSheaf_obj ≪≫ eI.symm⟩
  have hJClass : mk hJ.toInvertibleSheaf = mk M :=
    mk_eq_mk_iff.mpr ⟨eqToIso hJ.toInvertibleSheaf_obj ≪≫ eJ.symm⟩
  have hIF : (mk hI.toInvertibleSheaf)⁻¹ = F := by rw [hIClass,hM,zpow_neg_one,inv_inv]
  have hJF : (mk hJ.toInvertibleSheaf)⁻¹ = F := by rw [hJClass,hM,zpow_neg_one,inv_inv]
  refine ⟨hInt,hNoeth,hProj,hFact,hd,?_⟩
  intro intX noethX projX factX η
  let _ : IsIntegral X := intX
  let _ : AlgebraicGeometry.IsNoetherian X := noethX
  let _ : X.IsProjectiveOver k := projX
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := factX
  have hP : 0 ≤ classIntersectionNumber k X (primeDivisorClass η) F := by
    by_cases hi : (η:X) ∈ (I.support : Set X)
    · have hj : (η:X) ∉ (J.support : Set X) := fun hj => Set.disjoint_left.mp hSep hi hj
      rw [←hJF]
      exact actual_cartier_away_prime_nonnegative k hd J hJ η hj
    · rw [←hIF]
      exact actual_cartier_away_prime_nonnegative k hd I hI η hi
  have hPos : 0 ≤ classIntersectionNumber k X F (primeDivisorClass η) := by
    rw [classIntersectionNumber_comm]
    exact hP
  refine ⟨hPos,?_⟩
  have hReal : (classIntersectionForm k hd).baseChange ℝ
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul F)
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) =
      (classIntersectionNumber k X F (primeDivisorClass η):ℝ) := by
    rw [LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply]
    simp [zsmul_eq_mul]
  rw [hReal]
  exact_mod_cast hPos

end
end BiranII.NativeRuledFibreNef
