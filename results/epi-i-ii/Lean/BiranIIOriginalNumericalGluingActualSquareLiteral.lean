import BiranIIOriginalNumericalGluingActualSquare

namespace BiranII.OriginalNumericalGluingActualSquare.Literal
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.JointOrdinary BiranII.NativeRealPicardCurveReadback
open BiranII.OriginalNumericalGluingActualSquare
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'

theorem literal_actual_original_numerical_gluing_square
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
end BiranII.OriginalNumericalGluingActualSquare.Literal
