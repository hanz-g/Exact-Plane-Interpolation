import EPIPaperICobleSecondBlowupRelationKernel
import BiranIIReesChartPrincipal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Native second Rees chart presentation with the original consumer names.
A proof-independent positive-degree chart is used throughout, so choosing
its existing nonzero index affects no ring or map. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open BiranII HomogeneousLocalization Polynomial
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A]

def seamPairIdeal (a b : A) : Ideal A := Ideal.span ({a,b} : Set A)

theorem seamPairIdeal_symm (a b : A) : seamPairIdeal a b = seamPairIdeal b a :=
  congrArg Ideal.span (Set.pair_comm a b)

private theorem seamPairLeft_mem (a b : A) : a ∈ seamPairIdeal a b :=
  Ideal.subset_span (Set.mem_insert _ _)

abbrev seamPairNativeChart (a b : A) :=
  Away (reesAlgebra.grade (seamPairIdeal a b))
    (reesAlgebra.monomialDegreeOne (seamPairLeft_mem a b))

abbrev seamPairAdjoin (a b : A) : Subalgebra A (Localization.Away a) :=
  (seamPairIdeal a b).affineBlowup a (Localization.Away a)

def seamPairChartToAdjoin (a b : A) :
    seamPairNativeChart a b ≃ₐ[A] seamPairAdjoin a b :=
  reesAlgebra.awayEquivAffineBlowup (Localization.Away a) (seamPairLeft_mem a b)

variable [IsDomain A]

omit [IsDomain A] in
private theorem seamPairAdjoin_eq_range (a b : A) :
    seamPairAdjoin a b = (seamEval a b).range :=
  (Ideal.affineBlowup_span_pair_eq_adjoin a (Localization.Away a) b).trans
    (Algebra.adjoin_singleton_eq_range_aeval A
      (TauCeti.Localization.divBy b a : Localization.Away a))

private def seamEvalAdjoin (a b : A) : A[X] →ₐ[A] seamPairAdjoin a b :=
  (seamEval a b).codRestrict _ fun p =>
    (congrArg (fun S : Subalgebra A (Localization.Away a) => seamEval a b p ∈ S)
      (seamPairAdjoin_eq_range a b)).mpr ⟨p,rfl⟩

omit [IsDomain A] in
private theorem seamEvalAdjoin_surjective (a b : A) :
    Function.Surjective (seamEvalAdjoin a b) := by
  intro x
  have h : (x : Localization.Away a) ∈ (seamEval a b).range :=
    (congrArg (fun S : Subalgebra A (Localization.Away a) => (x : Localization.Away a) ∈ S)
      (seamPairAdjoin_eq_range a b)).mp x.property
  obtain ⟨p,hp⟩ := (seamEval a b).mem_range.mp h
  exact ⟨p,Subtype.ext hp⟩

def seamNativeEval (a b : A) : A[X] →ₐ[A] seamPairNativeChart a b :=
  (seamPairChartToAdjoin a b).symm.toAlgHom.comp (seamEvalAdjoin a b)

omit [IsDomain A] in
theorem seamNativeEval_val (a b : A) (p : A[X]) :
    (seamPairChartToAdjoin a b (seamNativeEval a b p) : Localization.Away a) =
      seamEval a b p := by
  change ((seamPairChartToAdjoin a b)
    ((seamPairChartToAdjoin a b).symm (seamEvalAdjoin a b p)) : Localization.Away a) = _
  exact congrArg Subtype.val ((seamPairChartToAdjoin a b).apply_symm_apply (seamEvalAdjoin a b p))

omit [IsDomain A] in
theorem seamNativeEval_surjective (a b : A) : Function.Surjective (seamNativeEval a b) :=
  (seamPairChartToAdjoin a b).symm.surjective.comp (seamEvalAdjoin_surjective a b)

theorem seamNativeEval_ker (a b : A) (ha : a ≠ 0)
    (hreg : ∀ x : A, b*x ∈ Ideal.span (Set.singleton a) → x ∈ Ideal.span (Set.singleton a)) :
    RingHom.ker (seamNativeEval a b).toRingHom = seamRelationIdeal a b := by
  rw [← seamEval_ker a b ha hreg]
  ext p
  have zeroRead :
      (seamPairChartToAdjoin a b (0 : seamPairNativeChart a b) : Localization.Away a) = 0 := by
    exact congrArg (fun x : seamPairAdjoin a b => (x : Localization.Away a))
      (map_zero (seamPairChartToAdjoin a b))
  have inj : Function.Injective
      (fun x : seamPairNativeChart a b =>
        (seamPairChartToAdjoin a b x : Localization.Away a)) :=
    Subtype.val_injective.comp (seamPairChartToAdjoin a b).injective
  change (seamNativeEval a b p = 0) ↔ (seamEval a b p = 0)
  constructor
  · intro hp
    exact (seamNativeEval_val a b p).symm.trans ((congrArg
      (fun x : seamPairNativeChart a b => (seamPairChartToAdjoin a b x : Localization.Away a))
        hp).trans zeroRead)
  · intro hp
    exact inj ((seamNativeEval_val a b p).trans (hp.trans zeroRead.symm))

def seamPairQuotientNativeEquiv (a b : A) (ha : a ≠ 0)
    (hreg : ∀ x : A, b*x ∈ Ideal.span (Set.singleton a) → x ∈ Ideal.span (Set.singleton a)) :
    (A[X] ⧸ seamRelationIdeal a b) ≃+* seamPairNativeChart a b :=
  (Ideal.quotEquivOfEq (seamNativeEval_ker a b ha hreg).symm).trans
    ((seamNativeEval a b).toRingHom.quotientKerEquivOfSurjective (seamNativeEval_surjective a b))

theorem seamPairQuotientNativeEquiv_mk_val (a b : A) (ha : a ≠ 0)
    (hreg : ∀ x : A, b*x ∈ Ideal.span (Set.singleton a) → x ∈ Ideal.span (Set.singleton a))
    (p : A[X]) :
    (seamPairChartToAdjoin a b
      (seamPairQuotientNativeEquiv a b ha hreg (Ideal.Quotient.mk _ p)) : Localization.Away a) =
      seamEval a b p := by
  simp only [seamPairQuotientNativeEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact seamNativeEval_val a b p

end EPIPaperI.CobleSecondBlowupChart
