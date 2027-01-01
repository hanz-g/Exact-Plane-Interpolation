import EPIPaperISexticOriginalImplicitEquation
import EPIPaperISexticActualAffineImageCore

/-! The literal dehomogenization of the verified original equation lies in the exact affine
image ideal on the real Y₀ open. This does not require the Hessian readback, an alternative
quotient, or a new chart. -/
noncomputable section

namespace EPIPaperISexticProj
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

def literalOriginalY0DehomCoords (i : Fin 3) : AffPlane K :=
  if i = 0 then 1 else if i = 1 then MvPolynomial.X 0 else MvPolynomial.X 1

def literalOriginalY0Dehom : SexticPlanePoly K →+* AffPlane K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (literalOriginalY0DehomCoords K)

def literalOriginalY0Equation : AffPlane K :=
  literalOriginalY0Dehom K (literalSexticImplicitEquation K)

private theorem affinePlaneMap_coord (j : Fin 2) :
    affinePlaneMap K (MvPolynomial.X j) = chartCoordinates K j.succ := by
  change chartPullback K ((planeWrite K) (MvPolynomial.X j)) = _
  rw [planeWrite, MvPolynomial.aeval_X]
  exact chartPullback_ratio K j.succ

theorem literalOriginalY0Dehom_chartPolynomial :
    (affinePlaneMap K).toRingHom.comp (literalOriginalY0Dehom K) = chartPolynomial K := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change affinePlaneMap K (MvPolynomial.eval₂Hom MvPolynomial.C
      (literalOriginalY0DehomCoords K) (MvPolynomial.C c)) = chartPolynomial K (MvPolynomial.C c)
    rw [MvPolynomial.eval₂Hom_C, chartPolynomial, MvPolynomial.eval₂Hom_C]
    exact (affinePlaneMap K).commutes c
  · intro j
    change affinePlaneMap K (MvPolynomial.eval₂Hom MvPolynomial.C
      (literalOriginalY0DehomCoords K) (MvPolynomial.X j)) = chartPolynomial K (planeY K j)
    rw [MvPolynomial.eval₂Hom_X', chartPolynomial_Y]
    rcases ((show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j) with rfl | rfl | rfl
    · change affinePlaneMap K 1 = 1
      exact map_one _
    · change affinePlaneMap K (MvPolynomial.X 0) = chartCoordinates K 1
      exact affinePlaneMap_coord K 0
    · change affinePlaneMap K (MvPolynomial.X 1) = chartCoordinates K 2
      exact affinePlaneMap_coord K 1

private theorem originalY0_mk_pullback (n : ℕ) (p : SexticPlanePoly K)
    (hp : p ∈ planeGrade K (n • (1 : ℕ))) :
    chartPullback K (Away.mk (planeGrade K) (planeY_grade K 0) n p hp) =
      chartPolynomial K p := by
  have h0 : chartPolynomial K (planeY K 0) = 1 := by
    rw [chartPolynomial_Y]
    rfl
  have hu : (targetDenom K).unit = 1 := by
    apply Units.ext
    exact (IsUnit.unit_spec (targetDenom K)).trans h0
  change Away.lift (planeGrade K) (chartPolynomial K) (targetDenom K)
      (Away.mk (planeGrade K) (planeY_grade K 0) n p hp) = _
  rw [Away.lift_mk, hu, one_pow, inv_one]
  change chartPolynomial K p * ((1 : (SrcA K)ˣ) : SrcA K) = chartPolynomial K p
  have hcoe : ((1 : (SrcA K)ˣ) : SrcA K) = (1 : SrcA K) := rfl
  exact (congrArg (fun u : SrcA K => chartPolynomial K p * u) hcoe).trans
    (mul_one (chartPolynomial K p))

theorem literalOriginalY0Equation_mem :
    literalOriginalY0Equation K ∈ affineImageIdeal K := by
  let p := literalSexticImplicitEquation K
  have hp : p ∈ planeGrade K (6 • (1 : ℕ)) := literalSexticImplicitEquation_homogeneous K
  have hz := (chartPullback_Y0_eq_zero_iff K 6 p hp).mpr
    (literalSexticImplicitEquation_substitution K)
  rw [originalY0_mk_pullback K 6 p hp] at hz
  rw [affineImageIdeal_exact, RingHom.mem_ker]
  have h := RingHom.congr_fun (literalOriginalY0Dehom_chartPolynomial K) p
  exact h.trans hz

theorem literalOriginalY0Equation_class_zero :
    Ideal.Quotient.mk (affineImageIdeal K) (literalOriginalY0Equation K) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (literalOriginalY0Equation_mem K)

end EPIPaperISexticProj
