import EPIPaperISexticActualAChart
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Paper I §13.6: the actual two-variable affine image ring.
The fraction-field extension is separate. -/
noncomputable section
open HomogeneousLocalization

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]
abbrev AffPlane := MvPolynomial (Fin 2) K

theorem planeRatio_normal (j : Fin 3) :
    planeRatio K j = EPIPaperISexticChartNorm.awayXRatio (0 : Fin 3) j := rfl

def planeReadPolynomial : MvPolynomial (Fin 3) K →ₐ[K] AffPlane K :=
  MvPolynomial.aeval (fun j : Fin 3 =>
    if j = 0 then 1 else if j = 1 then MvPolynomial.X 0 else MvPolynomial.X 1)

theorem planeReadPolynomial_zero : planeReadPolynomial K (MvPolynomial.X 0) = 1 := by
  simp [planeReadPolynomial]

def planeRead : Tgt0 K →ₐ[K] AffPlane K :=
  normLift (planeReadPolynomial K) (0 : Fin 3) (planeReadPolynomial_zero K)

def planeWrite : AffPlane K →ₐ[K] Tgt0 K :=
  MvPolynomial.aeval (fun j : Fin 2 => planeRatio K j.succ)

private theorem planeWrite_X (j : Fin 2) :
    planeWrite K (MvPolynomial.X j) = planeRatio K j.succ :=
  MvPolynomial.aeval_X _ j

theorem planeRead_planeRatio (j : Fin 3) :
    planeRead K (planeRatio K j) = planeReadPolynomial K (MvPolynomial.X j) := by
  exact normLift_ratio (planeReadPolynomial K) (0 : Fin 3) j (planeReadPolynomial_zero K)

theorem planeRead_planeWrite :
    (planeRead K).comp (planeWrite K) = AlgHom.id K (AffPlane K) := by
  apply MvPolynomial.algHom_ext
  intro j
  rcases ((show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) j) with rfl | rfl
  · change planeRead K ((planeWrite K) (MvPolynomial.X (0 : Fin 2))) = MvPolynomial.X 0
    simp [planeWrite, planeRead_planeRatio, planeReadPolynomial]
  · change planeRead K ((planeWrite K) (MvPolynomial.X (1 : Fin 2))) = MvPolynomial.X 1
    simp [planeWrite, planeRead_planeRatio, planeReadPolynomial]

theorem planeWrite_comp :
    (planeWrite K).comp (planeReadPolynomial K) = normMap K (0 : Fin 3) := by
  apply MvPolynomial.algHom_ext
  intro j
  rcases ((show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 from by decide) j) with rfl | rfl | rfl
  · change planeWrite K (planeReadPolynomial K (MvPolynomial.X (0 : Fin 3))) =
      normMap K 0 (MvPolynomial.X (0 : Fin 3))
    have hWrite : planeWrite K (planeReadPolynomial K (MvPolynomial.X (0 : Fin 3))) =
        (1 : Tgt0 K) :=
      (congrArg (fun p : AffPlane K => planeWrite K p)
        (planeReadPolynomial_zero K)).trans (map_one (planeWrite K))
    have hNorm : normMap K (0 : Fin 3) (MvPolynomial.X (0 : Fin 3)) = (1 : Tgt0 K) := by
      change normMap K (0 : Fin 3) (MvPolynomial.X (0 : Fin 3)) = (1 : Std K (Fin 3) 0)
      exact Eq.trans
        (MvPolynomial.aeval_X (EPIPaperISexticChartNorm.awayXRatio (R := K) (0 : Fin 3)) (0 : Fin 3))
        (EPIPaperISexticChartNorm.awayXRatio_self (R := K) (0 : Fin 3))
    exact Eq.trans hWrite (Eq.symm hNorm)
  · change planeWrite K (planeReadPolynomial K (MvPolynomial.X (1 : Fin 3))) =
      normMap K 0 (MvPolynomial.X (1 : Fin 3))
    have h : planeReadPolynomial K (MvPolynomial.X (1 : Fin 3)) =
        MvPolynomial.X (0 : Fin 2) := by simp [planeReadPolynomial]
    rw [h, planeWrite_X]
    exact (MvPolynomial.aeval_X (EPIPaperISexticChartNorm.awayXRatio (R := K) (0 : Fin 3)) (1 : Fin 3)).symm
  · change planeWrite K (planeReadPolynomial K (MvPolynomial.X (2 : Fin 3))) =
      normMap K 0 (MvPolynomial.X (2 : Fin 3))
    have h : planeReadPolynomial K (MvPolynomial.X (2 : Fin 3)) =
        MvPolynomial.X (1 : Fin 2) := by simp [planeReadPolynomial]
    rw [h, planeWrite_X]
    exact (MvPolynomial.aeval_X (EPIPaperISexticChartNorm.awayXRatio (R := K) (0 : Fin 3)) (2 : Fin 3)).symm

theorem planeWrite_surjective : Function.Surjective (planeWrite K) := by
  intro x
  obtain ⟨p, hp⟩ := normMap_surjective K (0 : Fin 3) x
  exact ⟨planeReadPolynomial K p, (DFunLike.congr_fun (planeWrite_comp K) p).trans hp⟩

def planeAffineIso : AffPlane K ≃ₐ[K] Tgt0 K := by
  have hinv : Function.LeftInverse (planeRead K) (planeWrite K) := by
    intro p
    change ((planeRead K).comp (planeWrite K)) p = (AlgHom.id K (AffPlane K)) p
    exact DFunLike.congr_fun (planeRead_planeWrite K) p
  exact AlgEquiv.ofBijective (planeWrite K) ⟨hinv.injective, planeWrite_surjective K⟩

private theorem actualSource_coeff (a : K) :
    literalRatPointSource K (algebraMap K (SrcA K) a) = algebraMap K (RatFunc K) a := by
  let e : K →+* RatFunc K := algebraMap K (RatFunc K)
  let ht : IsUnit (RatFunc.X : RatFunc K) := isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero
  change Away.lift (grade K) (paramPolynomial e (RatFunc.X : RatFunc K))
      (unitA e ht)
      (algebraMap (MvPolynomial.homogeneousSubmodule (Fin 2) K 0) (SrcA K)
        (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0) a)) = e a
  rw [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap]
  exact MvPolynomial.eval₂Hom_C _ _ _

private theorem actualChart_coeff (a : K) :
    chartPullback K (algebraMap K (Tgt0 K) a) = algebraMap K (SrcA K) a := by
  change Away.lift (planeGrade K) (chartPolynomial K) (targetDenom K)
      (algebraMap (MvPolynomial.homogeneousSubmodule (Fin 3) K 0) (Tgt0 K)
        (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 3) K 0) a)) =
    algebraMap K (SrcA K) a
  rw [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap]
  exact MvPolynomial.eval₂Hom_C _ _ _

def affineTargetPullback : Tgt0 K →ₐ[K] SrcA K where
  __ := chartPullback K
  commutes' := actualChart_coeff K

def affineRatPullback : Tgt0 K →ₐ[K] RatFunc K where
  __ := literalRatPointTarget K
  commutes' a := by
    change literalRatPointSource K (chartPullback K (algebraMap K (Tgt0 K) a)) =
      algebraMap K (RatFunc K) a
    rw [actualChart_coeff, actualSource_coeff]

def affinePlaneMap : AffPlane K →ₐ[K] SrcA K :=
  (affineTargetPullback K).comp (planeWrite K)

def affineRatMap : AffPlane K →ₐ[K] RatFunc K :=
  (affineRatPullback K).comp (planeWrite K)

theorem affineRatMap_coordinates (j : Fin 2) :
    affineRatMap K (MvPolynomial.X j) = if j = 0 then
      EPIPaperISexticRational.f K else EPIPaperISexticRational.g K := by
  rcases ((show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) j) with rfl | rfl
  · change (affineRatPullback K) ((planeWrite K) (MvPolynomial.X (0 : Fin 2))) = _
    rw [planeWrite, MvPolynomial.aeval_X]
    exact literalRatPointTarget_Y1 K
  · change (affineRatPullback K) ((planeWrite K) (MvPolynomial.X (1 : Fin 2))) = _
    rw [planeWrite, MvPolynomial.aeval_X]
    exact literalRatPointTarget_Y2 K

def affineImageIdeal : Ideal (AffPlane K) := RingHom.ker (affineRatMap K).toRingHom

theorem affineImageIdeal_exact :
    affineImageIdeal K = RingHom.ker (affinePlaneMap K).toRingHom := by
  ext p
  simp only [affineImageIdeal, RingHom.mem_ker]
  change literalRatPointSource K (affinePlaneMap K p) = 0 ↔ affinePlaneMap K p = 0
  exact ⟨fun e => literalRatPointSource_injective K (e.trans (map_zero _).symm),
    fun e => by rw [e,map_zero]⟩

instance affineImagePrime : (affineImageIdeal K).IsPrime :=
  RingHom.ker_isPrime (affineRatMap K).toRingHom

abbrev AffineImageRing := AffPlane K ⧸ affineImageIdeal K
/-- The prime quotient embeds in the same rational function field used by the actual chart. -/
def affineImageInclusion : AffineImageRing K →ₐ[K] RatFunc K :=
  Ideal.kerLiftAlg (affineRatMap K)

end EPIPaperISexticProj
