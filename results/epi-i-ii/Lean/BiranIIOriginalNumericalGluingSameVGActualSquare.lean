import BiranIIOriginalNumericalGluingActualSquare

namespace BiranII.OriginalNumericalGluingSameVGActualSquare
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.JointOrdinary BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'

/-- Finite original labels, with no replacement of the given label family. -/
@[instance_reducible] def originalMarkFintype {ι : Type w} {Marks : ι → Type w'}
    [Finite (Σ i, Marks i)] (i : ι) : Fintype (Marks i) := by
  let _ : Finite (Marks i) := Finite.of_injective
    (fun a => (⟨i,a⟩ : Σ j, Marks j)) (by
      intro a b h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  exact Fintype.ofFinite (Marks i)

private abbrev fixedStatement
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k))
    {ι : Type w} [fι : Finite ι] {Marks : ι → Type w'} [fsig : Finite (Σ i, Marks i)]
    (p : ι → (Spec (.of k) ⟶ Y))
    (m : (Σ i, Marks i) → (Spec (.of k) ⟶ Y))
    (ftS : Fintype (Σ i, Marks i)) : Prop :=
    let Jold : Y.IdealSheafData := ⨅ i, (p i).ker
    let I : Y.IdealSheafData := ⨅ a, (m a).ker
    let βold := Jold.blowupToBase
    let β := I.blowupToBase
    ∀ (hCartOld : ∀ i, ((p i).ker.comap βold).IsEffectiveCartier)
      (hCart : ∀ a, ((m a).ker.comap β).IsEffectiveCartier),
    let Xold := Jold.blowup
    let X := I.blowup
    let _ : Xold.Over (Spec (.of k)) := ⟨βold ≫ π⟩
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let _ : Fintype ι := @Fintype.ofFinite ι fι
    let _ : ∀ i, Fintype (Marks i) := @originalMarkFintype ι Marks fsig
    let _ : Fintype (Σ i, Marks i) := ftS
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
      ∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (n : (Σ i, Marks i) → ℝ),
        let Dold : NativeRealPic Xold := nativeRealPicPullback βold D₀ +
          ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (mk (hCartOld i).toInvertibleSheaf)
        let D : NativeRealPic X := nativeRealPicPullback β D₀ +
          ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (mk (hCart a).toInvertibleSheaf)
        (∀ i, (nV i)^2 = ∑ j : Marks i, (n ⟨i,j⟩)^2) →
        (classIntersectionForm k dx).baseChange ℝ D D =
          (classIntersectionForm k dO).baseChange ℝ Dold Dold

/-- Fix the actual Cartier proofs before the weights. The square is
independent of the nef hypothesis. The explicit finite-label enumeration
is the one used by the old VG receiver. -/
theorem actual_square_for_fixed_cartiers
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 2 π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type w} [fι : Finite ι] {Marks : ι → Type w'} [fsig : Finite (Σ i, Marks i)]
    (p : ι → (Spec (.of k) ⟶ Y)) (hp : ∀ i, p i ≫ π = 𝟙 _)
    (hOld : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (m : (Σ i, Marks i) → (Spec (.of k) ⟶ Y))
    (hm : ∀ a, m a ≫ π = 𝟙 _) (hNew : Function.Injective m)
    (ftS : Fintype (Σ i, Marks i)) : fixedStatement π p m ftS := by
  classical
  let _ : Fintype ι := @Fintype.ofFinite ι fι
  let _ : ∀ i, Fintype (Marks i) := @originalMarkFintype ι Marks fsig
  let ftNatural : Fintype (Σ i, Marks i) := Sigma.instFintype
  apply (congrArg (fixedStatement π p m) (Subsingleton.elim ftNatural ftS)).mp
  unfold fixedStatement
  intro Jold I βold β hCartOld hCart Xold X ovO ovX ftI ftM ftSM
  let _ : Xold.Over (Spec (.of k)) := ovO
  let _ : X.Over (Spec (.of k)) := ovX
  obtain ⟨hIO,hPO,hFO,dO,hIX,hPX,hFX,dx,hSq⟩ :=
    BiranII.OriginalNumericalGluingActualSquare.actual_original_numerical_gluing_square π hProj p hp hOld m hm hNew
  exact ⟨hIO,hPO,hFO,dO,hIX,hPX,hFX,dx,hSq hCartOld hCart⟩

end

end BiranII.OriginalNumericalGluingSameVGActualSquare
