import EPIPaperISexticOriginalImplicitEquation
import Mathlib.Algebra.BigOperators.Fin

/-! The actual retraction in the original coordinates Y₀=0. The monomial
readback and its principal kernel support the division proof separately. -/
noncomputable section

namespace EPIPaperISexticProj
universe u
variable (K : Type u) [Field K]

private def originalLineCoords (i : Fin 3) : SexticPlanePoly K :=
  if i = 0 then 0 else planeY K i

def literalSexticLineProjection : SexticPlanePoly K →+* SexticPlanePoly K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (originalLineCoords K)

def literalSexticBoundaryMonomial : SexticPlanePoly K :=
  (planeY K 1)^2 * (planeY K 2)^4

private theorem lineProjection_C (a : K) :
    literalSexticLineProjection K (MvPolynomial.C a) = MvPolynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem literalSexticLineProjection_Y (i : Fin 3) :
    literalSexticLineProjection K (planeY K i) = if i = 0 then 0 else planeY K i :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem literalSexticLineProjection_idempotent :
    (literalSexticLineProjection K).comp (literalSexticLineProjection K) =
      literalSexticLineProjection K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, lineProjection_C]
  · intro i
    change literalSexticLineProjection K (literalSexticLineProjection K (planeY K i)) =
      literalSexticLineProjection K (planeY K i)
    by_cases hi : i = 0
    · have h := (literalSexticLineProjection_Y K i).trans (ite_eq_left hi)
      simp only [h, map_zero]
    · have h := (literalSexticLineProjection_Y K i).trans (ite_eq_right hi)
      simp only [h]

theorem literalSexticLineProjection_homogeneous (q : SexticPlanePoly K) {n : ℕ}
    (hq : MvPolynomial.IsHomogeneous q n) :
    MvPolynomial.IsHomogeneous (literalSexticLineProjection K q) n := by
  have hg (i : Fin 3) : MvPolynomial.IsHomogeneous (originalLineCoords K i) 1 := by
    by_cases hi : i = 0
    · rw [originalLineCoords, ite_eq_left hi]
      exact MvPolynomial.isHomogeneous_zero (Fin 3) K 1
    · rw [originalLineCoords, ite_eq_right hi]
      exact planeY_grade K i
  change MvPolynomial.IsHomogeneous (MvPolynomial.eval₂ MvPolynomial.C (originalLineCoords K) q) n
  simpa only [one_mul] using hq.eval₂ MvPolynomial.C
    (originalLineCoords K) (fun c => MvPolynomial.isHomogeneous_C (Fin 3) c) hg

theorem literalSexticLineProjection_monomial (m : Fin 3 →₀ ℕ) (a : K) :
    literalSexticLineProjection K (MvPolynomial.monomial m a) =
      if m 0 = 0 then MvPolynomial.monomial m a else 0 := by
  change MvPolynomial.eval₂Hom MvPolynomial.C (originalLineCoords K)
    (MvPolynomial.monomial m a) = _
  rw [MvPolynomial.eval₂Hom_monomial]
  by_cases h : m 0 = 0
  · rw [ite_eq_left h, MvPolynomial.monomial_eq]
    congr 1
    unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = 0
    · subst i
      simp [h, originalLineCoords]
    · simp [originalLineCoords, hi, planeY]
  · rw [ite_eq_right h, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    change MvPolynomial.C a * ((0 : SexticPlanePoly K) ^ m 0 *
      (planeY K 1) ^ m 1 * (planeY K 2) ^ m 2) = 0
    simp [zero_pow h]

theorem literalSexticLineProjection_zero_dvd (q : SexticPlanePoly K)
    (h : literalSexticLineProjection K q = 0) : planeY K 0 ∣ q := by
  let I : Ideal (SexticPlanePoly K) := Ideal.span {planeY K 0}
  let π : SexticPlanePoly K →+* SexticPlanePoly K ⧸ I := Ideal.Quotient.mk I
  have hy : π (planeY K 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hπ : π.comp (literalSexticLineProjection K) = π := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, lineProjection_C]
    · intro i
      change π (literalSexticLineProjection K (planeY K i)) = π (planeY K i)
      rw [literalSexticLineProjection_Y]
      by_cases hi : i = 0
      · rw [ite_eq_left hi, hi, map_zero, hy]
      · rw [ite_eq_right hi]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π q = 0
  have ha := congrArg (fun f : SexticPlanePoly K →+* SexticPlanePoly K ⧸ I => f q) hπ
  change π (literalSexticLineProjection K q) = π q at ha
  rw [← ha, h, map_zero]

theorem literalSexticLineProjection_F :
    literalSexticLineProjection K (literalSexticImplicitEquation K) =
      literalSexticBoundaryMonomial K := by
  have hF : literalSexticImplicitEquation K =
      (planeY K 1)^2*(planeY K 2)^4 - 62742241*(planeY K 0)*(planeY K 1)^5 -
        (planeY K 0)*(planeY K 2)^5 + 64825464*(planeY K 0)^2*(planeY K 1)^3*(planeY K 2) -
        2083136*(planeY K 0)^3*(planeY K 1)*(planeY K 2)^2 - 5277319168*(planeY K 0)^6 := rfl
  have h0 := (literalSexticLineProjection_Y K 0).trans (ite_eq_left rfl)
  have h1 := (literalSexticLineProjection_Y K 1).trans (ite_eq_right (by decide : (1 : Fin 3) ≠ 0))
  have h2 := (literalSexticLineProjection_Y K 2).trans (ite_eq_right (by decide : (2 : Fin 3) ≠ 0))
  simp [hF, h0, h1, h2, literalSexticBoundaryMonomial]

end EPIPaperISexticProj
