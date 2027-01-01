import EPIPaperISexticOriginalNinePointCubic

/-! §13.3: the original pair lies in one projective fiber.
The same chosen degree-three form vanishes on both actual branches
of each of the nine other nodes. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

/-- The original three degree-six forms at the exact source point [a:1]. -/
def originalSexticParamVector (a : K) (j : Fin 3) : K :=
  paramPolynomial (RingHom.id K) a (forms K j)

theorem originalSexticPlaneEvaluateAtParam_eq_eval (a : K) (p : SexticPlanePoly K) :
    originalSexticPlaneEvaluateAtParam K a p =
      MvPolynomial.eval (originalSexticParamVector K a) p := by
  have h : (originalSexticPlaneEvaluateAtParam K a).toRingHom =
      MvPolynomial.eval (originalSexticParamVector K a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change paramPolynomial (RingHom.id K) a (literalSexticSubstitution K (MvPolynomial.C c)) =
        MvPolynomial.eval (originalSexticParamVector K a) (MvPolynomial.C c)
      simp only [literalSexticSubstitution, paramPolynomial, MvPolynomial.eval₂Hom_C,
        RingHom.id_apply, MvPolynomial.eval_C]
    · intro j
      change paramPolynomial (RingHom.id K) a (literalSexticSubstitution K (planeY K j)) =
        MvPolynomial.eval (originalSexticParamVector K a) (MvPolynomial.X j)
      simpa only [MvPolynomial.eval_X, originalSexticParamVector] using
        congrArg (paramPolynomial (RingHom.id K) a) (literalSexticSubstitution_Y K j)
  exact RingHom.congr_fun h p

variable [CharZero K] [IsAlgClosed K]

/-- Genuine cleared equality of the full homogeneous coordinate
vectors on the two exact branches of this original marked point. -/
theorem originalSexticParamVector_pair (j : ActualE0PairIndex) :
    let a := EPI.Roster.embed K (EPI.Roster.model.left j)
    let b := EPI.Roster.embed K (EPI.Roster.model.right j)
    b^2 • originalSexticParamVector K a = a^2 • originalSexticParamVector K b := by
  let a := EPI.Roster.embed K (EPI.Roster.model.left j)
  let b := EPI.Roster.embed K (EPI.Roster.model.right j)
  have h : (a^6+a)*b^2=(b^6+b)*a^2 ∧ (89*a^5+1)*b^2=(89*b^5+1)*a^2 :=
    EPI.Roster.model_pair K j
  funext l
  change b^2 * originalSexticParamVector K a l = a^2 * originalSexticParamVector K b l
  fin_cases l
  · change b^2 * (paramPolynomial (RingHom.id K) a (formA K)) =
      a^2 * (paramPolynomial (RingHom.id K) b (formA K))
    simp only [param_A]
    exact mul_comm (b^2) (a^2)
  · change b^2 * (paramPolynomial (RingHom.id K) a (formB K)) =
      a^2 * (paramPolynomial (RingHom.id K) b (formB K))
    simp only [param_B]
    exact (mul_comm (b^2) (a^6+a)).trans (h.1.trans (mul_comm (b^6+b) (a^2)))
  · change b^2 * (paramPolynomial (RingHom.id K) a (formC K)) =
      a^2 * (paramPolynomial (RingHom.id K) b (formC K))
    simp only [param_C]
    exact (mul_comm (b^2) (89*a^5+1)).trans (h.2.trans (mul_comm (89*b^5+1) (a^2)))

theorem originalSexticHomogeneousPairValue (j : ActualE0PairIndex)
    (p : SexticPlanePoly K) {n : ℕ} (hp : MvPolynomial.IsHomogeneous p n) :
    let a := EPI.Roster.embed K (EPI.Roster.model.left j)
    let b := EPI.Roster.embed K (EPI.Roster.model.right j)
    (b^2)^n * originalSexticPlaneEvaluateAtParam K a p =
      (a^2)^n * originalSexticPlaneEvaluateAtParam K b p := by
  let a := EPI.Roster.embed K (EPI.Roster.model.left j)
  let b := EPI.Roster.embed K (EPI.Roster.model.right j)
  have hv : b^2 • originalSexticParamVector K a = a^2 • originalSexticParamVector K b :=
    originalSexticParamVector_pair K j
  have h := congrArg (fun v : Fin 3 → K => MvPolynomial.eval v p) hv
  simpa only [originalSexticPlaneEvaluateAtParam_eq_eval, hp.eval_smul] using h

theorem originalSexticNinePointCubic_right (i j : ActualE0PairIndex) (hj : j ≠ i) :
    paramPolynomial (RingHom.id K) (EPI.Roster.embed K (EPI.Roster.model.right j))
      (literalSexticSubstitution K (originalSexticNinePointCubic K i).1) = 0 := by
  let a := EPI.Roster.embed K (EPI.Roster.model.left j)
  let b := EPI.Roster.embed K (EPI.Roster.model.right j)
  let p : SexticPlanePoly K := (originalSexticNinePointCubic K i).1
  have hp : MvPolynomial.IsHomogeneous p 3 := (originalSexticNinePointCubic K i).2
  have h : (b^2)^3 * originalSexticPlaneEvaluateAtParam K a p =
      (a^2)^3 * originalSexticPlaneEvaluateAtParam K b p :=
    originalSexticHomogeneousPairValue K j p hp
  have ha : a ≠ 0 :=
    (EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) j).ne_zero
  have hl : originalSexticPlaneEvaluateAtParam K a p = 0 :=
    originalSexticNinePointCubic_left K i j hj
  rw [hl, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (pow_ne_zero _ ha))

/-- The original cubic gives zero at both actual branches of each other node. -/
theorem originalSexticNinePointCubic_allOtherBranches (i j : ActualE0PairIndex)
    (hj : j ≠ i) (s : Bool) :
    paramPolynomial (RingHom.id K) (EPI.Roster.embed K (EPI.Roster.model.branch (s,j)))
      (literalSexticSubstitution K (originalSexticNinePointCubic K i).1) = 0 := by
  cases s
  · exact originalSexticNinePointCubic_left K i j hj
  · exact originalSexticNinePointCubic_right K i j hj

end EPIPaperISexticProj.E0AlgebraicSpecialization
