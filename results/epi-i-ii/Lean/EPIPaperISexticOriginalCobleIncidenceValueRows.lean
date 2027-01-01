import EPIPaperISexticOriginalNinePointCubicFrameFactor

/-! Value Jacobian at the sextic marks of Paper I, Section 13, with fixed nonzero
representatives for the marked image points. The calculation does not construct a normal arc. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleIncidenceValueRows :
    ↥(planeGrade K 6) →ₗ[K] (ActualE0PairIndex → K) :=
  LinearMap.pi (fun i => (originalSexticPlaneEvaluateAtParam K
    (EPI.Roster.embed K (EPI.Roster.model.left i))).toLinearMap.comp
      (planeGrade K 6).subtype)

theorem originalCobleIncidenceValueRows_read (F : ↥(planeGrade K 6)) (i : ActualE0PairIndex) :
    originalCobleIncidenceValueRows K F i =
      paramPolynomial (RingHom.id K) (EPI.Roster.embed K (EPI.Roster.model.left i))
        (literalSexticSubstitution K F.1) := rfl

private abbrev markedEval (i : ActualE0PairIndex) : SexticPlanePoly K →ₐ[K] K :=
  originalSexticPlaneEvaluateAtParam K (EPI.Roster.embed K (EPI.Roster.model.left i))

private theorem ownCubicValue_ne_zero (i : ActualE0PairIndex) :
    markedEval K i (originalSexticNinePointCubic K i).1 ≠ 0 := by
  intro h0
  apply originalSexticCubicZ_at_omitted_pair_ne_zero K i false
  change (literalEndpointParameter K 0
      (literalSexticSubstitution K (originalSexticNinePointCubic K i).1)).eval
    (EPI.Roster.embed K (EPI.Roster.model.left i)) = 0
  exact (originalZDehom_eval K _ _).trans h0

def originalCobleIncidenceCardinalSextic (i : ActualE0PairIndex) : ↥(planeGrade K 6) :=
  let C := originalSexticNinePointCubic K i
  let c := (markedEval K i C.1)^2
  ⟨MvPolynomial.C c⁻¹ * C.1^2,
    show (MvPolynomial.C c⁻¹ * C.1^2).IsHomogeneous 6 from
      (C.2.pow 2).C_mul c⁻¹⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem eval_normalizedSquare (e : SexticPlanePoly K →ₐ[K] K)
    (c : K) (P : SexticPlanePoly K) :
    e (MvPolynomial.C c⁻¹ * P^2) = c⁻¹ * (e P)^2 := by
  have hc : e (MvPolynomial.C c⁻¹) = c⁻¹ := e.commutes c⁻¹
  rw [map_mul, hc, map_pow]

theorem originalCobleIncidenceCardinalSextic_read (i j : ActualE0PairIndex) :
    originalCobleIncidenceValueRows K (originalCobleIncidenceCardinalSextic K i) j =
      if i = j then 1 else 0 := by
  classical
  let F : SexticPlanePoly K := (originalSexticNinePointCubic K i).1
  let c : K := (markedEval K i F)^2
  let H : ↥(planeGrade K 6) := originalCobleIncidenceCardinalSextic K i
  have hE : originalCobleIncidenceValueRows K H j = markedEval K j H.1 :=
    (originalCobleIncidenceValueRows_read K H j).trans
      (originalSexticPlaneEvaluateAtParam_read K _ H.1).symm
  have hF : H.1 = MvPolynomial.C c⁻¹ * F^2 := rfl
  have hMap : originalCobleIncidenceValueRows K H j = c⁻¹ * (markedEval K j F)^2 :=
    hE.trans ((congrArg (fun P : SexticPlanePoly K => markedEval K j P) hF).trans
      (eval_normalizedSquare K (markedEval K j) c F))
  have hVal : c⁻¹ * (markedEval K j F)^2 = if i = j then 1 else 0 := by
    by_cases he : i = j
    · subst j
      have hc : c ≠ 0 := pow_ne_zero 2 (ownCubicValue_ne_zero K i)
      rw [ite_eq_left rfl]
      exact inv_mul_cancel₀ hc
    · have hz : markedEval K j F = 0 :=
        originalSexticNinePointCubic_left K i j (Ne.symm he)
      rw [ite_eq_right he, hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  exact hMap.trans hVal

theorem originalCobleIncidenceValueRows_surjective :
    Function.Surjective (originalCobleIncidenceValueRows K) := by
  classical
  let E := originalCobleIncidenceValueRows K
  let F := originalCobleIncidenceCardinalSextic K
  intro v
  refine ⟨∑ i : ActualE0PairIndex, v i • F i, ?_⟩
  funext j
  change E (∑ i : ActualE0PairIndex, v i • F i) j = v j
  rw [map_sum, Finset.sum_apply]
  have hi (i : ActualE0PairIndex) :
      E (v i • F i) j = if i = j then v i else 0 := by
    rw [map_smul]
    change v i * E (F i) j = _
    rw [originalCobleIncidenceCardinalSextic_read K i j]
    by_cases h : i = j <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _ => hi i)]
  exact Finset.sum_ite_eq_of_mem' Finset.univ j v (Finset.mem_univ j)

end EPIPaperISexticProj.E0AlgebraicSpecialization
