import BiranIINativeOriginalDirectionCutOrder
import BiranIINativeOriginalMovingDirectionTaylorDerivative
import EPI.AdjointWeight
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.Division

/-! The exact original strict equation, at an arbitrary slope on either
of its two actual pivot charts, has the original homogeneous weighted
row condition. The already verified zero-slope support test is
transported by the actual linear shear; no new numerical rank proof. -/
namespace BiranII.NativeOriginalDirectionAllSlopeRows
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.PlaneBlowup MvPolynomial
open EPI.Leading EPI.Adjoint
open BiranII.NativeOriginalDirectionCutOrder BiranII.NativeOriginalMovingDirectionTaylorDerivative
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

/-- The homogeneous linear direction equation, normalized in pivot i. -/
def originalDirectionLinearFactor (i : Fin 2) (t : k) : R k :=
  X i.rev - C t * X i

private def shearImages (i : Fin 2) (t : k) (j : Fin 2) : R k :=
  if j = i then X j else X j + C t * X i

private def shearHom (i : Fin 2) (t : k) : R k →ₐ[k] R k :=
  MvPolynomial.aeval (shearImages i t)

private theorem shearHom_X (i : Fin 2) (t : k) (j : Fin 2) :
    shearHom i t (X j) = shearImages i t j :=
  MvPolynomial.aeval_X _ _

private theorem shearHom_C (i : Fin 2) (t b : k) :
    shearHom i t (C b) = C b :=
  MvPolynomial.aeval_C _ _

private theorem shearHom_zero (i : Fin 2) : shearHom i (0 : k) = AlgHom.id k (R k) := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [shearHom_X]
  change (if j = i then X j else X j + C (0 : k) * X i) = X j
  by_cases h : j = i
  · exact ite_eq_left h
  · rw [ite_eq_right h,map_zero,zero_mul,add_zero]

private theorem shearHom_comp (i : Fin 2) (t b : k) :
    (shearHom i t).comp (shearHom i b) = shearHom i (t+b) := by
  apply MvPolynomial.algHom_ext
  intro j
  change shearHom i t (shearHom i b (X j)) = shearHom i (t+b) (X j)
  rw [shearHom_X i b j,shearHom_X i (t+b) j]
  by_cases h : j=i
  · simp [shearImages,h,shearHom_X]
  · simp only [shearImages,ite_eq_right h,map_add,map_mul,shearHom_X,
      shearHom_C,ite_true]
    ring

private def directionShear (i : Fin 2) (t : k) : R k ≃ₐ[k] R k :=
  AlgEquiv.ofAlgHom (shearHom i t) (shearHom i (-t))
    ((shearHom_comp i t (-t)).trans (by rw [add_neg_cancel,shearHom_zero]))
    ((shearHom_comp i (-t) t).trans (by rw [neg_add_cancel,shearHom_zero]))

private theorem shear_top (i : Fin 2) (t : k) (q : R k) (j : ℕ) :
    top j (directionShear i t q) = directionShear i t (top j q) := by
  have hVar (a : Fin 2) : (shearImages i t a).IsHomogeneous 1 := by
    unfold shearImages
    by_cases h : a=i
    · rw [ite_eq_left h]
      exact isHomogeneous_X k a
    · rw [ite_eq_right h]
      exact (isHomogeneous_X k a).add (isHomogeneous_C_mul_X t i)
  change weightedHomogeneousComponent (1 : Fin 2 → ℕ) j
      (MvPolynomial.aeval (shearImages i t) q) =
    MvPolynomial.aeval (shearImages i t) (weightedHomogeneousComponent (1 : Fin 2 → ℕ) j q)
  exact weightedHomogeneousComponent_aeval
    (v := (1 : Fin 2 → ℕ)) (w := (1 : Fin 2 → ℕ)) hVar q j

private theorem shear_direction_factor (i : Fin 2) (t : k) :
    directionShear i t (originalDirectionLinearFactor i t) = X i.rev := by
  have hne : i.rev ≠ i := by fin_cases i <;> decide
  change shearHom i t (X i.rev - C t * X i) = _
  rw [map_sub,map_mul,shearHom_X i t i.rev,shearHom_C,shearHom_X i t i]
  simp only [shearImages,ite_eq_right hne,ite_true,add_sub_cancel_right]

private theorem polar_shear (i : Fin 2) (t : k) (q : R k) :
    polarMap i (directionShear i t q) =
      EPI.PolynomialJet.shift (0,t) (polarMap i q) := by
  have h : (polarMap i).comp (shearHom i t).toRingHom =
      (EPI.PolynomialJet.shift (0,t)).toRingHom.comp (polarMap i) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change polarMap i (shearHom i t (C b)) =
        EPI.PolynomialJet.shift (0,t) (polarMap i (C b))
      exact (congrArg (polarMap i) (shearHom_C i t b)).trans
        ((polarMap_C i b).trans ((EPI.PolynomialJet.shift_C (0,t) b).symm.trans
          (congrArg (EPI.PolynomialJet.shift (0,t)) (polarMap_C i b).symm)))
    · intro j
      change polarMap i (shearHom i t (X j)) =
        EPI.PolynomialJet.shift (0,t) (polarMap i (X j))
      have h0 : polarMap i (X i : R k) = X 0 := by rw [polarMap_X,ray_eq,mul_one]
      have h1 : polarMap i (X i.rev : R k) = X 0 * X 1 := by rw [polarMap_X,ray_rev]
      have hs0 : EPI.PolynomialJet.shift (0,t) (X 0 : R k) = X 0 := by
        rw [EPI.PolynomialJet.shift_X]
        change X 0 + C (0 : k) = X 0
        rw [map_zero,add_zero]
      have hs1 : EPI.PolynomialJet.shift (0,t) (X 1 : R k) = X 1 + C t :=
        EPI.PolynomialJet.shift_X (0,t) 1
      have hj : j=i ∨ j=i.rev := by fin_cases i <;> fin_cases j <;> decide
      rcases hj with rfl | rfl
      · simp only [shearHom_X,shearImages,ite_true,h0,hs0]
      · have hne : i.rev ≠ i := by fin_cases i <;> decide
        simp only [shearHom_X,shearImages,ite_eq_right hne,map_add,map_mul,
          h1,polarMap_C,h0,hs0,hs1]
        ring
  exact DFunLike.congr_fun h q

private theorem top_zero_of_support_order (q : R k) (ℓ j : ℕ)
    (hOrd : ∀ a ∈ q.support, ℓ ≤ a.degree) (hj : j<ℓ) : top j q = 0 := by
  ext a
  rw [top,coeff_homogeneousComponent,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  by_cases h : a.degree=j
  · rw [ite_eq_left h]
    by_contra! hn
    have hb := hOrd a (mem_support_iff.mpr hn)
    omega
  · rw [ite_eq_right h]

private theorem shear_support_order (i : Fin 2) (t : k) (q : R k) (ℓ : ℕ)
    (hOrd : ∀ a ∈ q.support, ℓ ≤ a.degree) :
    ∀ a ∈ (directionShear i t q).support, ℓ ≤ a.degree := by
  intro a ha
  by_contra! hbad
  have hTop : top a.degree (directionShear i t q) = 0 := by
    rw [shear_top,top_zero_of_support_order q ℓ a.degree hOrd hbad,map_zero]
  have hh := congrArg (fun f : R k => f.coeff a) hTop
  rw [top,coeff_homogeneousComponent,ite_eq_left rfl,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hh
  exact (mem_support_iff.mp ha) hh

private theorem cut_shear (i : Fin 2) (t : k) (q : R k) (ℓ : ℕ)
    (hOrd : ∀ a ∈ q.support, ℓ ≤ a.degree) :
    cut i ℓ (directionShear i t q) =
      EPI.PolynomialJet.shift (0,t) (cut i ℓ q) := by
  have h := polar_shear i t q
  have h₀ := divide (q := q) (m := ℓ) i hOrd
  have h₁ := divide (q := directionShear i t q) (m := ℓ) i
    (shear_support_order i t q ℓ hOrd)
  have hs0 : EPI.PolynomialJet.shift (0,t) (X 0 : R k) = X 0 := by
    rw [EPI.PolynomialJet.shift_X]
    change X 0 + C (0 : k) = X 0
    rw [map_zero,add_zero]
  rw [h₀,h₁,map_mul,map_pow,hs0] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) h

private theorem X_pow_dvd_support (i : Fin 2) (q : R k) (m : ℕ) :
    X i ^ m ∣ q ↔ ∀ d ∈ q.support, m ≤ d i := by
  rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_one_dvd_iff_modMonomial_eq_zero]
  constructor
  · intro h d hd
    by_contra! hbad
    have hle : ¬ Finsupp.single i m ≤ d := fun h => (not_le_of_gt hbad) (Finsupp.single_le_iff.mp h)
    have hq := congrArg (fun a : R k => a.coeff d) h
    rw [MvPolynomial.coeff_modMonomial_of_not_le q hle,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hq
    exact (mem_support_iff.mp hd) hq
  · intro h
    ext d
    by_cases hle : Finsupp.single i m ≤ d
    · rw [MvPolynomial.coeff_modMonomial_of_le q hle,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    · rw [MvPolynomial.coeff_modMonomial_of_not_le q hle,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
      by_contra! hn
      exact hle (Finsupp.single_le_iff.mpr (h d (mem_support_iff.mpr hn)))

private theorem support_axis_weight (i : Fin 2) (q : R k) (N : ℕ) :
    (∀ d ∈ q.support, N ≤ d.degree+d i) ↔ Weight (X i) N q := by
  constructor
  · intro h j
    apply (X_pow_dvd_support i (top j q) (N-j)).mpr
    intro d hd
    have hn := mem_support_iff.mp hd
    have hdeg : d.degree=j := by
      by_contra hne
      apply hn
      rw [top,coeff_homogeneousComponent,ite_eq_right hne]
    have hq : d ∈ q.support := by
      apply mem_support_iff.mpr
      rw [top,coeff_homogeneousComponent,ite_eq_left hdeg] at hn
      exact hn
    have hbound := h d hq
    omega
  · intro h d hd
    have hq : d ∈ (top d.degree q).support := by
      apply mem_support_iff.mpr
      rw [top,coeff_homogeneousComponent,ite_eq_left rfl]
      exact mem_support_iff.mp hd
    have hbound := (X_pow_dvd_support i (top d.degree q) (N-d.degree)).mp
      (h d.degree) d hq
    omega

private theorem shear_weight (i : Fin 2) (t : k) (q : R k) (N : ℕ) :
    Weight (originalDirectionLinearFactor i t) N q ↔
      Weight (X i.rev) N (directionShear i t q) := by
  have h (j : ℕ) :
      (originalDirectionLinearFactor i t)^(N-j) ∣ top j q ↔
        (X i.rev : R k)^(N-j) ∣ top j (directionShear i t q) := by
    have hMap : directionShear i t ((originalDirectionLinearFactor i t)^(N-j)) ∣
        directionShear i t (top j q) ↔
        (originalDirectionLinearFactor i t)^(N-j) ∣ top j q :=
      map_dvd_iff (directionShear i t)
    rw [map_pow,shear_direction_factor,← shear_top] at hMap
    exact hMap.symm
  exact forall_congr' h

/-- Full strict-order/weighted-row equivalence on both actual pivots at
every slope. This is the actual polynomial condition needed by c6 and
the existing original Near.node_iff theorem. -/
theorem actual_original_direction_strict_weighted_rows
    (p : k × k) (i : Fin 2) (t : k) (ℓ n : ℕ) (f : R k)
    (hOrder : f ∈ markedIdeal p ^ ℓ) :
    strict p i ℓ f ∈ markedIdeal (0,t)^n ↔
      Weight (originalDirectionLinearFactor i t) (ℓ+n) (EPI.PolynomialJet.shift p f) := by
  let q := EPI.PolynomialJet.shift p f
  have hOrd : ∀ d ∈ q.support, ℓ ≤ d.degree := by
    intro d hd
    exact le_of_not_gt (fun h => mem_support_iff.mp hd (EPI.Incidence.Coble.low hOrder d h))
  have hShift :
      strict p i ℓ f ∈ markedIdeal (0,t)^n ↔
        EPI.PolynomialJet.shift (0,t) (strict p i ℓ f) ∈ markedIdeal ((0 : k),0)^n := by
    rw [EPI.PolynomialJet.marked_iff,EPI.PolynomialJet.marked_iff]
    simp only [EPI.Incidence.Coble.Cusp.unshift]
  have hCut : EPI.PolynomialJet.shift (0,t) (strict p i ℓ f) =
      cut i ℓ (directionShear i t q) := by
    rw [strict,EPI.Incidence.Coble.Smoothing.atPoint_eq]
    exact (cut_shear i t q ℓ hOrd).symm
  have hZero :
      EPI.PolynomialJet.shift (0,t) (strict p i ℓ f) ∈ markedIdeal ((0 : k),0)^n ↔
        ∀ d ∈ (directionShear i t q).support, ℓ+n ≤ d.degree+d i.rev := by
    rw [hCut]
    exact actual_direction_cut_origin_order k i ℓ n (directionShear i t q)
      (shear_support_order i t q ℓ hOrd)
  exact hShift.trans (hZero.trans ((support_axis_weight i.rev (directionShear i t q) (ℓ+n)).trans
    (shear_weight i t q (ℓ+n)).symm))

/-- The same original weighted row condition is exactly the existing
actual slope Hasse readout, at every order. -/
theorem actual_original_direction_weighted_rows_hasse
    (p : k × k) (i : Fin 2) (t : k) (ℓ n : ℕ) (f : R k)
    (hOrder : f ∈ markedIdeal p ^ ℓ) :
    Weight (originalDirectionLinearFactor i t) (ℓ+n) (EPI.PolynomialJet.shift p f) ↔
      ∀ a b : ℕ, a+b<n → (slopeHasseRow (strict p i ℓ f) a b).eval t = 0 := by
  rw [← actual_original_direction_strict_weighted_rows p i t ℓ n f hOrder,
    EPI.PolynomialJet.marked_iff]
  simp only [actual_slopeHasseRow_eval]

end
end BiranII.NativeOriginalDirectionAllSlopeRows
