import EPIPaperISexticLiteralChartCore
import EPIPaperISexticActualAffineImageCore
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! Paper I §13.6: finite as a module on the actual source D₊(A) over the
true target D₊(Y₀). Purely ring-level; no assertion on the B and C charts. -/
noncomputable section
open AlgebraicGeometry HomogeneousLocalization
open scoped Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]

def aChartT : SrcA K := zToA K (zCoord K)

@[simp] theorem aChartT_rat :
    literalRatPointSource K (aChartT K) = EPIPaperISexticRational.t K := by
  have h₁ : literalRatPointSource K (aChartT K) = ratZ K (zCoord K) :=
    DFunLike.congr_fun (literalRatPointSource_comp_z K) (zCoord K)
  have h₂ : ratZ K (zCoord K) = RatZPolynomial K (MvPolynomial.X (0 : Fin 2)) :=
    normLift_ratio (RatZPolynomial K) (1 : Fin 2) (0 : Fin 2) (RatZPolynomial_denom K)
  have h₃ : RatZPolynomial K (MvPolynomial.X (0 : Fin 2)) = EPIPaperISexticRational.t K :=
    MvPolynomial.aeval_X (paramCoords (RatFunc.X : RatFunc K)) (0 : Fin 2)
  exact Eq.trans h₁ (Eq.trans h₂ h₃)

@[simp] theorem aChartF_rat :
    literalRatPointSource K (ratioBA K) = EPIPaperISexticRational.f K := by
  have h := literalRatPointTarget_Y1 K
  change literalRatPointSource K (chartPullback K (planeRatio K 1)) =
    EPIPaperISexticRational.f K at h
  rw [chartPullback_Y1] at h
  exact h

/-- Actual inverse of the source parameter, using the original B/A. -/
def aChartTInv : SrcA K := ratioBA K - (aChartT K)^4

theorem aChartTInv_rat :
    literalRatPointSource K (aChartTInv K) = (EPIPaperISexticRational.t K)⁻¹ := by
  rw [aChartTInv, map_sub, map_pow, aChartF_rat, aChartT_rat, EPIPaperISexticRational.f]
  exact add_sub_cancel_left _ _

theorem aChartT_mul_inv : aChartT K * aChartTInv K = 1 := by
  apply literalRatPointSource_injective K
  rw [map_mul, aChartT_rat, aChartTInv_rat, map_one]
  exact EPIPaperISexticRational.t_mul_inv K

theorem aChartT_monic_relation :
    (aChartT K)^5 + 1 = ratioBA K * aChartT K := by
  apply literalRatPointSource_injective K
  rw [map_add, map_pow, map_one, map_mul, aChartT_rat, aChartF_rat]
  exact (EPIPaperISexticRational.f_mul_t K).symm

def aChartMonic : (Tgt0 K)[X] :=
  Polynomial.X^5 + (1 - Polynomial.C (planeRatio K 1) * Polynomial.X)

private theorem aChartMonic_tail_bound :
    (1 - Polynomial.C (planeRatio K 1) * Polynomial.X : (Tgt0 K)[X]).natDegree ≤ 1 := by
  have h₁ : (1 : (Tgt0 K)[X]).natDegree ≤ 1 := by simp
  have h₂ : (Polynomial.C (planeRatio K 1) * Polynomial.X).natDegree ≤ 1 := by
    simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le (planeRatio K 1) 1
  exact (Polynomial.natDegree_sub_le_of_le h₁ h₂).trans (max_le le_rfl le_rfl)

theorem aChartMonic_monic : (aChartMonic K).Monic := by
  apply Polynomial.monic_X_pow_add
  exact lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.mp (aChartMonic_tail_bound K))
    (by decide : (1 : WithBot ℕ) < 5)

theorem aChartMonic_degree : (aChartMonic K).natDegree = 5 := by
  have h01 : (0 : Tgt0 K) ≠ 1 := by
    intro h
    have e : (0 : AffPlane K) = 1 := by
      simpa only [map_zero, map_one] using congrArg (planeRead K) h
    exact zero_ne_one e
  let : Nontrivial (Tgt0 K) := ⟨⟨0, 1, h01⟩⟩
  unfold aChartMonic
  have hlow : (1 - Polynomial.C (planeRatio K 1) * Polynomial.X).natDegree <
      (Polynomial.X^5 : (Tgt0 K)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (aChartMonic_tail_bound K) (by decide : (1 : ℕ) < 5)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlow, Polynomial.natDegree_X_pow]

theorem aChartMonic_aeval :
    letI : Algebra (Tgt0 K) (SrcA K) := (chartPullback K).toAlgebra
    Polynomial.aeval (aChartT K) (aChartMonic K) = 0 := by
  let : Algebra (Tgt0 K) (SrcA K) := (chartPullback K).toAlgebra
  have hC : Polynomial.aeval (aChartT K) (Polynomial.C (planeRatio K 1)) = ratioBA K :=
    Eq.trans (Polynomial.aeval_C _ _) (chartPullback_Y1 K)
  simp only [aChartMonic, map_add, map_pow, map_sub, map_one, map_mul, Polynomial.aeval_X, hC]
  linear_combination aChartT_monic_relation K

def zToAAlg : SrcZ K →ₐ[K] SrcA K where
  __ := zToA K
  commutes' a := HomogeneousLocalization.awayMap_algebraMap (zOther_grade K) (A_factored K) a

theorem aChartT_adjoin :
    letI : Algebra (Tgt0 K) (SrcA K) := (chartPullback K).toAlgebra
    Algebra.adjoin (Tgt0 K) ({aChartT K} : Set (SrcA K)) = ⊤ := by
  let : Algebra (Tgt0 K) (SrcA K) := (chartPullback K).toAlgebra
  let : Algebra (SrcZ K) (SrcA K) := (zToA K).toAlgebra
  let : IsLocalization.Away (zCoord K) (SrcA K) := AChart_localization K
  let U := Algebra.adjoin (Tgt0 K) ({aChartT K} : Set (SrcA K))
  have hT : aChartT K ∈ U := Algebra.subset_adjoin (by simp)
  have hF : ratioBA K ∈ U := by
    rw [← chartPullback_Y1 K]
    exact U.algebraMap_mem _
  have hInv : aChartTInv K ∈ U := U.sub_mem hF (U.pow_mem hT 4)
  let : IsScalarTower K (Tgt0 K) (SrcA K) :=
    IsScalarTower.of_algebraMap_eq' (by
      change algebraMap K (SrcA K) = (chartPullback K).comp (algebraMap K (Tgt0 K))
      exact (affineTargetPullback K).comp_algebraMap.symm)
  let W := U.restrictScalars K
  have zToA_mem (a : SrcZ K) : zToA K a ∈ U := by
    obtain ⟨p, rfl⟩ := zPoly_surjective K a
    let tU : W := ⟨aChartT K, hT⟩
    let pU : K[X] →ₐ[K] W := Polynomial.aeval tU
    have he : W.val.comp pU = (zToAAlg K).comp (zPoly K) := by
      apply Polynomial.algHom_ext
      have h₁ : (W.val.comp pU) Polynomial.X = aChartT K :=
        congrArg (fun x : W => (x : SrcA K)) (Polynomial.aeval_X tU)
      have h₂ : ((zToAAlg K).comp (zPoly K)) Polynomial.X = aChartT K :=
        congrArg (zToA K) (Polynomial.aeval_X (zCoord K))
      exact Eq.trans h₁ (Eq.symm h₂)
    have hp := DFunLike.congr_fun he p
    change ((pU p : W) : SrcA K) = zToA K (zPoly K p) at hp
    rw [← hp]
    exact (pU p).property
  apply top_unique
  intro x _
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (zCoord K) x
  change x * (aChartT K)^n = zToA K a at ha
  have hx : x * (aChartT K)^n * (aChartTInv K)^n = x := by
    rw [mul_assoc, ← mul_pow, aChartT_mul_inv, one_pow, mul_one]
  rw [← hx, ha]
  exact U.mul_mem (zToA_mem a) (U.pow_mem hInv n)

theorem aChart_five_power_span :
    letI : Algebra (Tgt0 K) (SrcA K) := (chartPullback K).toAlgebra
    Submodule.span (Tgt0 K) (Set.range (fun i : Fin 5 => (aChartT K)^(i : ℕ))) = ⊤ := by
  classical
  let : Algebra (Tgt0 K) (SrcA K) := (chartPullback K).toAlgebra
  have h := Submodule.span_range_natDegree_eq_adjoin (aChartMonic_monic K) (aChartMonic_aeval K)
  rw [aChartMonic_degree, aChartT_adjoin, Algebra.top_toSubmodule] at h
  have hSet : (↑(Finset.image ((aChartT K) ^ ·) (Finset.range 5)) : Set (SrcA K)) =
      Set.range (fun i : Fin 5 => (aChartT K)^(i : ℕ)) := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, hn⟩, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, n.isLt, rfl⟩
  rwa [hSet] at h

theorem actual_A_chart_ring_finite :
    letI : Algebra (Tgt0 K) (SrcA K) := (chartPullback K).toAlgebra
    Module.Finite (Tgt0 K) (SrcA K) := by
  let : Algebra (Tgt0 K) (SrcA K) := (chartPullback K).toAlgebra
  let G : Set (SrcA K) := Set.range (fun i : Fin 5 => (aChartT K)^(i : ℕ))
  have hspan : Submodule.span (Tgt0 K) G = (⊤ : Submodule (Tgt0 K) (SrcA K)) :=
    aChart_five_power_span K
  have hfg : (Submodule.span (Tgt0 K) G).FG := Submodule.fg_span (Set.finite_range _)
  exact ⟨hspan ▸ hfg⟩

/-- Finiteness over the normalized three-chart family's actual member i=0. -/
theorem actual_normalized_A_ring_finite :
    letI : Algebra (PlaneChart K 0) (FormChart K 0) := (literalPullback K 0).toAlgebra
    Module.Finite (PlaneChart K 0) (FormChart K 0) := by
  let P (f : Tgt0 K →+* SrcA K) : Prop :=
    letI : Algebra (Tgt0 K) (SrcA K) := f.toAlgebra
    Module.Finite (Tgt0 K) (SrcA K)
  have h : P (chartPullback K) := actual_A_chart_ring_finite K
  exact (literalPullback_A K).symm ▸ h

end EPIPaperISexticProj
