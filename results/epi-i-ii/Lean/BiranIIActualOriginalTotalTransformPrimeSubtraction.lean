import BiranIIActualOriginalFiniteMarkedTowerTotalTransforms
import EPIPaperICommonNefMultiply
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! II Proposition 4.3: the actual prime curve on the given original
fixed blowup supplies an effective native Cartier ideal, not a guessed
numerical class. Its natural multiples give the actual residual line
and the necessary section injection, and the original signed H²
vanishing applies to the residual plane degree. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.GeometricNef
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_total_transform_prime_subtraction
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (π : X ⟶ Spec (.of k)) {n : ℕ}
    (H : LineBundleClass X) (E : Fin n → LineBundleClass X)
    (hBasis : OriginalTotalTransformBasisInput k π n H E) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    let D (d : ℤ) (w : Fin n → ℤ) := H^d * ∏ i, E i ^ (-w i)
    ∀ η : CodimensionOnePoint X,
      ∃ (a : ℤ) (b : Fin n → ℤ), primeDivisorClass η = D a b ∧
        ∀ (d : ℤ) (w : Fin n → ℤ) (l : ℕ),
          -2 ≤ d-(l : ℤ)*a →
          LineBundleClass.eulerCharBelow k
            (D (d-(l : ℤ)*a) (fun i => w i-(l : ℤ)*b i)) 3 ≤
              (betti k (D d w) 0 : ℤ) := by
  classical
  intro overX D η
  let _ : X.Over (Spec (.of k)) := overX
  unfold OriginalTotalTransformBasisInput at hBasis
  obtain ⟨_hInt,hProper,hSmooth,hProj,hGen,_hSelf,_hCross,_hDiag,_hOther,hTwo⟩ := hBasis
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : X.IsProjectiveOver k := hProj
  have hDim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)).le
  let C : LineBundleClass X := primeDivisorClass η
  let I : X.IdealSheafData :=
    vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X)
  have hCart : I.IsEffectiveCartier :=
    isEffectiveCartier_vanishingIdeal_closure_singleton η.property
  have hCartC : C = (mk hCart.toInvertibleSheaf)⁻¹ := primeDivisorClass_def η
  have hIclass : mk hCart.toInvertibleSheaf = C⁻¹ := by
    rw [hCartC,inv_inv]
  obtain ⟨a,b,hC⟩ := hGen C
  have hC' : C = D a b := hC
  have hDadd (d d' : ℤ) (w w' : Fin n → ℤ) :
      D (d+d') (fun i => w i+w' i) = D d w * D d' w' := by
    change H^(d+d') * (∏ i, E i ^ (-(w i+w' i))) =
      (H^d * ∏ i, E i ^ (-w i)) * (H^d' * ∏ i, E i ^ (-w' i))
    simp only [zpow_add,neg_add,Finset.prod_mul_distrib]
    ac_rfl
  have hDpow (d : ℤ) (w : Fin n → ℤ) (t : ℤ) :
      (D d w)^t = D (d*t) (fun i => w i*t) := by
    change (H^d * (∏ i, E i ^ (-w i)))^t =
      H^(d*t) * ∏ i, E i ^ (-(w i*t))
    rw [mul_zpow,← Finset.prod_zpow]
    simp only [← zpow_mul,neg_mul]
  refine ⟨a,b,hC',?_⟩
  intro d w l hd
  let R := D (d-(l : ℤ)*a) (fun i => w i-(l : ℤ)*b i)
  let hPow : (I^l).IsEffectiveCartier := TauCeti.isEffectiveCartier_pow hCart l
  have hPowClass : mk hPow.toInvertibleSheaf = (D a b)^(-(l : ℤ)) := by
    rw [mk_toInvertibleSheaf_pow hCart l,hIclass,hC',← zpow_natCast,inv_zpow']
  have hResidual : D d w * (D a b)^(-(l : ℤ)) = R := by
    rw [hDpow,← hDadd]
    have hd' : d + a * (-(l : ℤ)) = d-(l : ℤ)*a := by ring
    have hw' : (fun i => w i + b i*(-(l : ℤ))) = (fun i => w i-(l : ℤ)*b i) := by
      funext i
      ring
    rw [hd',hw']
  have hZeroBound := (EPI.Incidence.Coble.GeometricNef.subtract k hDim hPow (D d w)).1
  rw [hPowClass,hResidual] at hZeroBound
  obtain ⟨Q,hQ⟩ := LineBundleClass.mk_surjective R
  have hQclass : mk Q = H^(d-(l : ℤ)*a) * ∏ i, E i ^ (-(w i-(l : ℤ)*b i)) := hQ
  have hQTwo := hTwo (d-(l : ℤ)*a) hd (fun i => w i-(l : ℤ)*b i) Q hQclass
  have hBettiTwo : betti k R 2 = 0 := by
    rw [← hQ,betti_mk]
    let _ : Subsingleton (Cohomology Q.obj 2) := hQTwo
    exact Module.finrank_zero_of_subsingleton
  have hEuler := surface_euler k R
  change LineBundleClass.eulerCharBelow k R 3 =
    (betti k R 0 : ℤ) - betti k R 1 + betti k R 2 at hEuler
  rw [hBettiTwo] at hEuler
  change LineBundleClass.eulerCharBelow k R 3 ≤ (betti k (D d w) 0 : ℤ)
  omega

end
end BiranII.JointOrdinary
