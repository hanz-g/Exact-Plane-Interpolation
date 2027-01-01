import BiranIIActualOriginalMarkedStagePrimitiveGram
import BiranIINativeRealPicardCurveReadback
import BiranIIJointOrdinarySmoothMarks
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Blowup.Ample
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.Data.Fintype.BigOperators

namespace BiranII.OriginalNumericalGluingActualSquare
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.JointOrdinary BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'

private theorem surfaceFact {k : Type u} [Field k] {Y : Scheme.{u}}
    [IsIntegral Y] (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] :
    ∀ x : Y, UniqueFactorizationMonoid (Y.presheaf.stalk x) := by
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  intro x
  let _ := isRegularLocalRing_stalk_of_smooth π x
  infer_instance

/-- Actual square of the real class on the genuine finite ordinary
point blowup, with the same Cartier ideal classes as the original DNC
readback. The base may be any integral smooth projective surface. -/
theorem actual_marked_point_blowup_real_square
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 2 π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {J : Type w} [Fintype J] (m : J → (Spec (.of k) ⟶ Y))
    (hm : ∀ j, m j ≫ π = 𝟙 _) (hd : Function.Injective (fun j => m j (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ j, (m j).ker
    let X := I.blowup
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let _ : Y.IsProjectiveOver k := hProj
    let _ : ∀ x : Y, UniqueFactorizationMonoid (Y.presheaf.stalk x) := surfaceFact π
    let dy : topologicalKrullDim Y ≤ 2 :=
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)).le
    ∃ (hIX : IsIntegral X) (hPX : X.IsProjectiveOver k)
      (hFX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (dx : topologicalKrullDim X ≤ 2),
      let _ : IsIntegral X := hIX
      let _ : X.IsProjectiveOver k := hPX
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFX
      ∀ (hCart : ∀ j, ((m j).ker.comap β).IsEffectiveCartier)
        (D₀ : NativeRealPic Y) (n : J → ℝ),
        let D : NativeRealPic X := nativeRealPicPullback β D₀ +
          ∑ j, n j ⊗ₜ[ℤ] Additive.ofMul (mk (hCart j).toInvertibleSheaf)
        (classIntersectionForm k dx).baseChange ℝ D D =
          (classIntersectionForm k dy).baseChange ℝ D₀ D₀ - ∑ j, (n j)^2 := by
  classical
  intro I X β ovY ovX pY fY dy
  let _ : Y.Over (Spec (.of k)) := ovY
  let _ : X.Over (Spec (.of k)) := ovX
  let _ : Y.IsProjectiveOver k := pY
  let _ : ∀ x : Y, UniqueFactorizationMonoid (Y.presheaf.stalk x) := fY
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
  let _ : β.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hPX : X.IsProjectiveOver k := I.isProjectiveOver_blowup k
  have hOff : (I.support.compl : Set ↥Y).Nonempty :=
    actual_original_surface_off_finite_marks_nonempty π m hm hd
  have hSupp : I.support ≠ ⊤ := by
    intro h
    obtain ⟨y,hy⟩ := hOff
    change y ∉ I.support at hy
    exact hy ((congrArg (fun U : TopologicalSpace.Closeds Y => y ∈ U) h).mpr
      (show y ∈ (⊤ : TopologicalSpace.Closeds Y) from Set.mem_univ y))
  have hIX : IsIntegral X := I.isIntegral_blowup hSupp
  let _ : IsIntegral X := hIX
  let _ : SmoothOfRelativeDimension 2 (β ≫ π) := smooth_marks π m hm hd
  have hFX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := surfaceFact (β ≫ π)
  have dx : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (β ≫ π) (n := 2)).le
  refine ⟨hIX,hPX,hFX,dx,?_⟩
  intro ix px fx hCart D₀ n D
  let _ : IsIntegral X := ix
  let _ : X.IsProjectiveOver k := px
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := fx
  obtain ⟨hCart',hBase,hCross,hDiag,hOther⟩ :=
    actual_original_marked_stage_primitive_gram π m hm hd
  have heq : hCart' = hCart := Subsingleton.elim _ _
  subst hCart'
  let A (j : J) : LineBundleClass X := mk (hCart j).toInvertibleSheaf
  let P := nativeRealPicPullback β
  let BX := (classIntersectionForm k dx).baseChange ℝ
  let BY := (classIntersectionForm k dy).baseChange ℝ
  have hCrossA (b : LineBundleClass Y) (j : J) :
      classIntersectionNumber k X (LineBundleClass.pullback β b) (A j) = 0 := by
    have h := hCross b j
    change classIntersectionNumber k X (LineBundleClass.pullback β b) (A j)⁻¹ = 0 at h
    rw [classIntersectionNumber_inv_right k dx] at h
    omega
  have hAA (i j : J) :
      classIntersectionNumber k X (A i) (A j) = if i = j then -1 else 0 := by
    by_cases h : i = j
    · subst j
      simpa using (classIntersectionNumber_inv_inv k dx (A i) (A i)).symm.trans (hDiag i)
    · simpa [h] using (classIntersectionNumber_inv_inv k dx (A i) (A j)).symm.trans (hOther i j h)
  have hPB (x y : NativeRealPic Y) : BX (P x) (P y) = BY x y := by
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      induction y using TensorProduct.inductionOn with
      | tmul s b =>
        simp only [BX,BY,P,nativeRealPicPullback,LinearMap.baseChange_tmul,
          LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply,
          Scheme.Hom.toMul_picardPullbackLinearMap_apply]
        have hb : classIntersectionNumber k X (LineBundleClass.pullback β a.toMul)
            (LineBundleClass.pullback β b.toMul) =
            classIntersectionNumber k Y a.toMul b.toMul := hBase a.toMul b.toMul
        exact congrArg (fun z : ℤ => z • (r * s)) hb
      | add x y hx hy =>
        simp only [map_add,hx,hy]
    | add x x' hx hx' =>
      simp only [map_add,LinearMap.add_apply,hx,hx']
  let U (j : J) : NativeRealPic X := n j ⊗ₜ[ℤ] Additive.ofMul (A j)
  have hPU (x : NativeRealPic Y) (j : J) : BX (P x) (U j) = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      simp only [BX,P,U,nativeRealPicPullback,LinearMap.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply,
        Scheme.Hom.toMul_picardPullbackLinearMap_apply]
      change classIntersectionNumber k X (LineBundleClass.pullback β a.toMul) (A j) •
        (r * n j) = 0
      exact (congrArg (fun z : ℤ => z • (r * n j)) (hCrossA a.toMul j)).trans
        (zero_smul ℤ (r * n j))
    | add x y hx hy =>
      simp only [map_add,LinearMap.add_apply,hx,hy,add_zero]
  have hUU (i j : J) : BX (U i) (U j) = if i = j then -(n i)^2 else 0 := by
    simp only [BX,U,LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply]
    change classIntersectionNumber k X (A i) (A j) • (n i * n j) =
      if i = j then -(n i)^2 else 0
    rw [hAA i j]
    by_cases h : i = j
    · subst j
      simp [pow_two]
    · simp [h]
  have hSymm : BX.IsSymm := by
    change ((classIntersectionForm k dx).baseChange ℝ).IsSymm
    exact (LinearMap.BilinForm.isSymm_iff).mpr
      (LinearMap.BilinForm.IsSymm.baseChange (R := ℤ) ℝ
        (B₂ := classIntersectionForm k dx)
        ((LinearMap.BilinForm.isSymm_iff).mp (classIntersectionForm_isSymm k dx)))
  have hPS : BX (P D₀) (∑ j, U j) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero (fun j _ => hPU D₀ j)
  have hSP : BX (∑ j, U j) (P D₀) = 0 :=
    (hSymm.eq _ _).trans hPS
  have hSS : BX (∑ j, U j) (∑ j, U j) = -(∑ j, (n j)^2) := by
    calc
      _ = ∑ i, ∑ j, BX (U i) (U j) := by
        rw [LinearMap.map_sum₂]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_sum]
      _ = ∑ i, -(n i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single i]
        · simpa using hUU i i
        · intro j _ hij
          simpa [Ne.symm hij] using hUU i j
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      _ = _ := Finset.sum_neg_distrib (fun i : J => (n i)^2)
  change BX (P D₀ + ∑ j, U j) (P D₀ + ∑ j, U j) =
    BY D₀ D₀ - ∑ j, (n j)^2
  simp only [map_add,LinearMap.add_apply,hPB,hPS,hSP,hSS,add_zero,zero_add,sub_eq_add_neg]

/-- Exact square clause of II Prop. 2.1, on the same old p and new m
rosters and their actual Cartier ideal classes, for every D₀ and all
real coefficients. No central nefness is needed for this identity. -/
theorem actual_original_numerical_gluing_square
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 2 π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type w} [Fintype ι] {Marks : ι → Type w'} [∀ i, Fintype (Marks i)]
    (p : ι → (Spec (.of k) ⟶ Y)) (hp : ∀ i, p i ≫ π = 𝟙 _)
    (hOld : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (m : (Σ i, Marks i) → (Spec (.of k) ⟶ Y))
    (hm : ∀ a, m a ≫ π = 𝟙 _) (hNew : Function.Injective m) :
    let Jold : Y.IdealSheafData := ⨅ i, (p i).ker
    let I : Y.IdealSheafData := ⨅ a, (m a).ker
    let βold := Jold.blowupToBase
    let β := I.blowupToBase
    let Xold := Jold.blowup
    let X := I.blowup
    let _ : Xold.Over (Spec (.of k)) := ⟨βold ≫ π⟩
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
    ∃ (hIO : IsIntegral Xold) (hPO : Xold.IsProjectiveOver k)
      (hFO : ∀ x : Xold, UniqueFactorizationMonoid (Xold.presheaf.stalk x))
      (dO : topologicalKrullDim Xold ≤ 2)
      (hIX : IsIntegral X) (hPX : X.IsProjectiveOver k)
      (hFX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (dx : topologicalKrullDim X ≤ 2),
      let _ : IsIntegral Xold := hIO
      let _ : Xold.IsProjectiveOver k := hPO
      let _ : ∀ x : Xold, UniqueFactorizationMonoid (Xold.presheaf.stalk x) := hFO
      let _ : IsIntegral X := hIX
      let _ : X.IsProjectiveOver k := hPX
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFX
      ∀ (hCartOld : ∀ i, ((p i).ker.comap βold).IsEffectiveCartier)
        (hCart : ∀ a, ((m a).ker.comap β).IsEffectiveCartier)
        (D₀ : NativeRealPic Y) (nV : ι → ℝ) (n : (Σ i, Marks i) → ℝ),
        let Dold : NativeRealPic Xold := nativeRealPicPullback βold D₀ +
          ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (mk (hCartOld i).toInvertibleSheaf)
        let D : NativeRealPic X := nativeRealPicPullback β D₀ +
          ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (mk (hCart a).toInvertibleSheaf)
        (∀ i, (nV i)^2 = ∑ j : Marks i, (n ⟨i,j⟩)^2) →
        (classIntersectionForm k dx).baseChange ℝ D D =
          (classIntersectionForm k dO).baseChange ℝ Dold Dold := by
  classical
  intro Jold I βold β Xold X ovOld ovX
  let _ : Xold.Over (Spec (.of k)) := ovOld
  let _ : X.Over (Spec (.of k)) := ovX
  have hPoint : Function.Injective (fun a => m a (⊥ : PrimeSpectrum k)) := by
    intro a b hab
    apply hNew
    have hc : IsLocalRing.closedPoint k = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    have hPt : m a (IsLocalRing.closedPoint k) = m b (IsLocalRing.closedPoint k) := by
      rw [hc]
      exact hab
    let _ : IsIso (π.residueFieldMap (m a (IsLocalRing.closedPoint k))) :=
      TauCeti.AlgebraicGeometry.isIso_residueFieldMap_of_section (hm a) _
    exact TauCeti.AlgebraicGeometry.hom_ext_of_isIso_residueFieldMap
      ((hm a).trans (hm b).symm) hPt
  obtain ⟨hIO,hPO,hFO,dO,hSqO⟩ :=
    actual_marked_point_blowup_real_square π hProj p hp hOld
  obtain ⟨hIX,hPX,hFX,dx,hSqX⟩ :=
    actual_marked_point_blowup_real_square π hProj m hm hPoint
  refine ⟨hIO,hPO,hFO,dO,hIX,hPX,hFX,dx,?_⟩
  intro iO pO fO iX pX fX hCartOld hCart D₀ nV n Dold D hBalance
  let _ : IsIntegral Xold := iO
  let _ : Xold.IsProjectiveOver k := pO
  let _ : ∀ x : Xold, UniqueFactorizationMonoid (Xold.presheaf.stalk x) := fO
  let _ : IsIntegral X := iX
  let _ : X.IsProjectiveOver k := pX
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := fX
  have hn : (∑ a : Σ i, Marks i, (n a)^2) = ∑ i, (nV i)^2 := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun i _ => (hBalance i).symm)
  have hX := hSqX hCart D₀ n
  have hO := hSqO hCartOld D₀ nV
  rw [hn] at hX
  exact hX.trans hO.symm

end
end BiranII.OriginalNumericalGluingActualSquare
