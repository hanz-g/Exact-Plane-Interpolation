import EPIPaperICobleSecondNativeExceptionalPowerFrame
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Frames after the actual affine exceptional base change. We tensor
the actual ideal-power module, not its image as an ideal in the
quotient ring. The overlap comparison is made in that one tensor module. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open BiranII TensorProduct
open scoped TensorProduct

universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

abbrev nativeChartPowerIdeal (n : ℕ) : Ideal (actualReesChart I t) :=
  (I ^ n).map (algebraMap A (actualReesChart I t))

def nativeChartPowerGenerator (n : ℕ) : nativeChartPowerIdeal I t n :=
  ⟨(algebraMap A (actualReesChart I t) t.val) ^ n,
    by
      let B := actualReesChart I t
      let c : B := (algebraMap A B t.val) ^ n
      have h : (I ^ n).map (algebraMap A B) = Ideal.span (Set.singleton c) :=
        actualReesChart_power_principal I t n
      change c ∈ (I ^ n).map (algebraMap A B)
      exact (congrArg (fun J : Ideal B => c ∈ J) h).mpr
        (Ideal.mem_span_singleton_self c)⟩

/-- Tensoring the actual native chart power frame gives the affine
pullback frame along the actual exceptional quotient. -/
theorem nativeExceptionalPower_baseChangeFrame [IsDomain A] (n : ℕ) :
    let B := actualReesChart I t
    let C := nativeExceptionalChartRing I t
    let P := nativeChartPowerIdeal I t n
    ∃ e : C ≃ₗ[C] (C ⊗[B] P), ∀ x : C,
      e x = x ⊗ₜ[B] nativeChartPowerGenerator I t n := by
  let B := actualReesChart I t
  let C := nativeExceptionalChartRing I t
  let P := nativeChartPowerIdeal I t n
  obtain ⟨e, he⟩ := nativeExceptionalPower_frame I t n
  let E : C ≃ₗ[C] (C ⊗[B] P) :=
    (AlgebraTensorModule.rid B C C).symm.trans (e.baseChange B C B P)
  have hg : e 1 = nativeChartPowerGenerator I t n :=
    Subtype.ext ((he 1).trans (one_mul _))
  refine ⟨E, ?_⟩
  intro x
  change (e.baseChange B C B P) ((AlgebraTensorModule.rid B C C).symm x) = _
  rw [AlgebraTensorModule.rid_symm_apply, LinearEquiv.baseChange_tmul, hg]

abbrev nativeOverlapPowerIdeal (n : ℕ) : Ideal (reesOverlap I t s) :=
  (nativeChartPowerIdeal I t n).map (reesOverlapLeftRing I t s)

def nativeOverlapPowerLeftGenerator (n : ℕ) : nativeOverlapPowerIdeal I t s n :=
  ⟨reesOverlapLeftRing I t s (nativeChartPowerGenerator I t n),
    Ideal.mem_map_of_mem _ (nativeChartPowerGenerator I t n).property⟩

def nativeOverlapPowerRightGenerator (n : ℕ) : nativeOverlapPowerIdeal I t s n :=
  ⟨cobleSecondNativeOverlapRight I t s (nativeChartPowerGenerator I s n), by
    change cobleSecondNativeOverlapRight I t s ((algebraMap A (actualReesChart I s) s.val) ^ n) ∈ _
    rw [nativeExceptionalPower_overlap]
    exact Ideal.mul_mem_right ((reesOverlapLeftRing I t s (reesChartRatio I t s)) ^ n)
      (nativeOverlapPowerIdeal I t s n) (nativeOverlapPowerLeftGenerator I t s n).property⟩

abbrev nativeExceptionalOverlapRatio :=
  Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s)
    (reesOverlapLeftRing I t s (reesChartRatio I t s))

private theorem nativePowerBalance {S M N : Type u} [CommRing S]
    [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N]
    (a : S) (m : M) (x : N) :
    TensorProduct.tmul S m (a • x) = TensorProduct.tmul S (a • m) x :=
  (TensorProduct.smul_tmul (R := S) (R' := S) a m x).symm

/-- The true transition is the n-th power of the reduced native ratio.
It acts on the tensor of the original ideal-power generator, not on
its (zero, for positive n) image as a ring element. -/
theorem nativeExceptionalPower_baseChangeTransition (n : ℕ) :
    let R := reesOverlap I t s
    let C := R ⧸ nativeExceptionalOverlapIdeal I t s
    IsUnit ((nativeExceptionalOverlapRatio I t s) ^ n) ∧
      ((1 : C) ⊗ₜ[R] nativeOverlapPowerRightGenerator I t s n) =
        (nativeExceptionalOverlapRatio I t s) ^ n •
          ((1 : C) ⊗ₜ[R] nativeOverlapPowerLeftGenerator I t s n) := by
  let R := reesOverlap I t s
  let C := R ⧸ nativeExceptionalOverlapIdeal I t s
  let P := nativeOverlapPowerIdeal I t s n
  let q := Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s)
  let r : R := reesOverlapLeftRing I t s (reesChartRatio I t s)
  let L : P := nativeOverlapPowerLeftGenerator I t s n
  let H : P := nativeOverlapPowerRightGenerator I t s n
  have hUnit : IsUnit (q r) := by
    apply IsUnit.of_mul_eq_one (q (cobleSecondNativeOverlapRight I t s (reesChartRatio I s t)))
    rw [← map_mul, cobleSecondNativeOverlap_ratios_mul, map_one]
  have hGen : H = r ^ n • L := by
    apply Subtype.ext
    change cobleSecondNativeOverlapRight I t s
      ((algebraMap A (actualReesChart I s) s.val) ^ n) =
      r ^ n * reesOverlapLeftRing I t s ((algebraMap A (actualReesChart I t) t.val) ^ n)
    let a₀ : R := reesOverlapLeftRing I t s ((algebraMap A (actualReesChart I t) t.val) ^ n)
    have hSwap : a₀ * (r ^ n) = (r ^ n) * a₀ := mul_comm a₀ (r ^ n)
    exact (nativeExceptionalPower_overlap I t s n).trans hSwap
  refine ⟨hUnit.pow n, ?_⟩
  let tm : C → P → C ⊗[R] P := fun y z => TensorProduct.tmul R y z
  let c₀ : C := (q r) ^ n
  change tm 1 H = c₀ • tm 1 L
  have hScalar : r ^ n • (1 : C) = c₀ := by
    change q (r ^ n) * 1 = (q r) ^ n
    exact (mul_one _).trans (map_pow q r n)
  have hScalarLeft :
      c₀ • tm (1 : C) L = tm (c₀ • (1 : C)) L :=
    TensorProduct.smul_tmul' (R := R) c₀ (1 : C) L
  have hOne : c₀ • (1 : C) = c₀ := by
    change c₀ * 1 = c₀
    exact mul_one c₀
  calc
    _ = tm (1 : C) (r ^ n • L) := congrArg (tm (1 : C)) hGen
    _ = tm (r ^ n • (1 : C)) L := nativePowerBalance (S := R) (r ^ n) (1 : C) L
    _ = tm c₀ L := congrArg (fun a : C => tm a L) hScalar
    _ = _ := (hScalarLeft.trans (congrArg (fun a : C => tm a L) hOne)).symm

end EPIPaperI.CobleSecondBlowupChart
