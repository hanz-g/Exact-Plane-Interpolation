import EPI.RosterAlgebraic
import EPIPaperISexticOriginalVeroneseGradedCodimension
import EPIPaperISexticActualChart

/-! §13.3, the actual nonzero homogeneous cubic through the nine
other marked images. Each row pulls back along the original sextic
and evaluates at its original left-branch parameter. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

/-- Evaluation using the true degree-six substitution and the genuine
parameter [a:1], before any projective dehomogenization at the image. -/
def originalSexticPlaneEvaluateAtParam (a : K) : SexticPlanePoly K →ₐ[K] K where
  toRingHom := (paramPolynomial (RingHom.id K) a).comp (literalSexticSubstitution K)
  commutes' c := by
    change paramPolynomial (RingHom.id K) a (literalSexticSubstitution K (MvPolynomial.C c)) = c
    simp only [literalSexticSubstitution, paramPolynomial, MvPolynomial.eval₂Hom_C, RingHom.id_apply]

theorem originalSexticPlaneEvaluateAtParam_read (a : K) (p : SexticPlanePoly K) :
    originalSexticPlaneEvaluateAtParam K a p =
      paramPolynomial (RingHom.id K) a (literalSexticSubstitution K p) := rfl

abbrev OriginalSexticNineOtherMarks (i : ActualE0PairIndex) :=
  {j : ActualE0PairIndex // j ≠ i}

theorem originalSexticNineOtherMarks_card (i : ActualE0PairIndex) :
    Fintype.card (OriginalSexticNineOtherMarks i) = 9 := by
  let e : {j : ActualE0PairIndex // j = i} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨i,rfl⟩
      left_inv := fun j => Subtype.ext j.property.symm
      right_inv := fun j => Subsingleton.elim _ j }
  have he : Fintype.card {j : ActualE0PairIndex // j = i} = 1 :=
    (Fintype.card_congr e).trans (by simp)
  change Fintype.card {j : ActualE0PairIndex // ¬j = i} = 9
  rw [Fintype.card_subtype_compl (fun j : ActualE0PairIndex => j = i), he]
  exact congrArg (fun n : ℕ => n-1) (show Fintype.card ActualE0PairIndex = 10 by decide)

variable [CharZero K] [IsAlgClosed K]

/-- The nine actual evaluation rows; neither arbitrary constants nor
nine points from the separate cuspidal-cubic construction. -/
def originalSexticNinePointCubicRows (i : ActualE0PairIndex) :
    ↥(planeGrade K 3) →ₗ[K] (OriginalSexticNineOtherMarks i → K) :=
  LinearMap.pi (fun j => (originalSexticPlaneEvaluateAtParam K
    (EPI.Roster.embed K (EPI.Roster.model.left j.1))).toLinearMap.comp
      (planeGrade K 3).subtype)

theorem originalSexticNinePointCubicRows_read (i : ActualE0PairIndex)
    (p : ↥(planeGrade K 3)) (j : OriginalSexticNineOtherMarks i) :
    originalSexticNinePointCubicRows K i p j =
      paramPolynomial (RingHom.id K) (EPI.Roster.embed K (EPI.Roster.model.left j.1))
        (literalSexticSubstitution K p.1) := rfl

theorem originalSexticNinePointCubic_exists (i : ActualE0PairIndex) :
    ∃ p : ↥(planeGrade K 3), p ≠ 0 ∧ ∀ j : ActualE0PairIndex, j ≠ i →
      paramPolynomial (RingHom.id K) (EPI.Roster.embed K (EPI.Roster.model.left j))
        (literalSexticSubstitution K p.1) = 0 := by
  classical
  let f := originalSexticNinePointCubicRows K i
  have hsrc : Module.finrank K ↥(planeGrade K 3) = 10 :=
    (literalPlaneGrade_finrank K 3).trans (by decide)
  have htgt : Module.finrank K (OriginalSexticNineOtherMarks i → K) = 9 := by
    rw [Module.finrank_pi, originalSexticNineOtherMarks_card]
  have hni : ¬ Function.Injective f := fun hinj => by
    have h : Module.finrank K ↥(planeGrade K 3) ≤
        Module.finrank K (OriginalSexticNineOtherMarks i → K) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    rw [hsrc, htgt] at h
    omega
  by_contra hex
  apply hni
  intro p q he
  by_contra hne
  apply hex
  refine ⟨p-q, sub_ne_zero.mpr hne, ?_⟩
  intro j hj
  have hz : f (p-q) = 0 := by rw [map_sub,he,sub_self]
  exact congrFun hz ⟨j,hj⟩

/-- A single chosen form supplies both branch reads and the frame in
later stages; the choice is a genuine nonzero original plane form. -/
def originalSexticNinePointCubic (i : ActualE0PairIndex) : ↥(planeGrade K 3) :=
  Classical.choose (originalSexticNinePointCubic_exists K i)

theorem originalSexticNinePointCubic_ne_zero (i : ActualE0PairIndex) :
    (originalSexticNinePointCubic K i : SexticPlanePoly K) ≠ 0 := by
  intro hz
  exact (Classical.choose_spec (originalSexticNinePointCubic_exists K i)).1 (Subtype.ext hz)

theorem originalSexticNinePointCubic_left (i j : ActualE0PairIndex) (hj : j ≠ i) :
    paramPolynomial (RingHom.id K) (EPI.Roster.embed K (EPI.Roster.model.left j))
      (literalSexticSubstitution K (originalSexticNinePointCubic K i).1) = 0 :=
  (Classical.choose_spec (originalSexticNinePointCubic_exists K i)).2 j hj

end EPIPaperISexticProj.E0AlgebraicSpecialization
