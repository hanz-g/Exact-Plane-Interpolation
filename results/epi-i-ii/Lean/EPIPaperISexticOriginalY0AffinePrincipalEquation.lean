import EPIPaperISexticOriginalPrincipalKernel
import EPIPaperISexticOriginalAffineEquationVanishing

/-! A direct passage from the verified homogeneous equation to the ideal of the original affine
image. It uses the actual chart write/read maps, not an unrelated isomorphic affine plane. -/
noncomputable section
open HomogeneousLocalization
namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem literalOriginalY0PlaneRead_mk (n : ℕ) (p : SexticPlanePoly K)
    (hp : p ∈ planeGrade K (n • (1 : ℕ))) :
    planeRead K (Away.mk (planeGrade K) (planeY_grade K 0) n p hp) =
      literalOriginalY0Dehom K p := by
  let φ := (planeReadPolynomial K).toRingHom
  have hy : φ (planeY K 0) = 1 := planeReadPolynomial_zero K
  let h : IsUnit (φ (planeY K 0)) :=
    hy ▸ (isUnit_one : IsUnit (1 : AffPlane K))
  have hu : h.unit = 1 := by
    apply Units.ext
    exact (IsUnit.unit_spec h).trans hy
  change Away.lift (planeGrade K) φ h (Away.mk (planeGrade K) (planeY_grade K 0) n p hp) =
    literalOriginalY0Dehom K p
  rw [Away.lift_mk, hu, one_pow, inv_one]
  change φ p * ((1 : (AffPlane K)ˣ) : AffPlane K) = literalOriginalY0Dehom K p
  have hcoe : ((1 : (AffPlane K)ˣ) : AffPlane K) = (1 : AffPlane K) := rfl
  exact ((congrArg (fun u : AffPlane K => φ p * u) hcoe).trans (mul_one (φ p))).trans
    (show φ p = literalOriginalY0Dehom K p from rfl)

theorem literalOriginalY0AffineIdeal_eq_span [CharZero K] :
    affineImageIdeal K = Ideal.span ({literalOriginalY0Equation K} : Set (AffPlane K)) := by
  apply le_antisymm
  · intro g hg
    have hz : chartPullback K (planeWrite K g) = 0 := by
      rw [affineImageIdeal_exact, RingHom.mem_ker] at hg
      exact hg
    obtain ⟨n, p, hp, hp'⟩ :=
      Away.mk_surjective (planeGrade K) (planeY_grade K 0) (planeWrite K g)
    have hsub : literalSexticSubstitution K p = 0 :=
      (chartPullback_Y0_eq_zero_iff K n p hp).mp
        ((congrArg (chartPullback K) hp').trans hz)
    have hpI : p ∈ literalSexticProjectiveIdeal K := RingHom.mem_ker.mpr hsub
    rw [literalSexticOriginalProjectiveIdeal_eq_span_implicitEquation K] at hpI
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hpI
    have hread : planeRead K (planeWrite K g) = g :=
      DFunLike.congr_fun (planeRead_planeWrite K) g
    have hg' : literalOriginalY0Dehom K p = g :=
      (literalOriginalY0PlaneRead_mk K n p hp).symm.trans
        ((congrArg (planeRead K) hp').trans hread)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨literalOriginalY0Dehom K w, ?_⟩
    calc
      g = literalOriginalY0Dehom K p := hg'.symm
      _ = literalOriginalY0Dehom K (literalSexticImplicitEquation K * w) :=
        congrArg (literalOriginalY0Dehom K) hw
      _ = literalOriginalY0Equation K * literalOriginalY0Dehom K w := map_mul _ _ _
  · apply Ideal.span_le.mpr
    intro g hg
    have h : g = literalOriginalY0Equation K := Set.mem_singleton_iff.mp hg
    exact h.symm ▸ literalOriginalY0Equation_mem K

end EPIPaperISexticProj
