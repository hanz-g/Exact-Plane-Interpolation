import EPIPaperISexticOriginalBinaryProjActualRegularLocus

/-! Assemble finitely many single-source-point principal parts in the
same original generic field. The resulting rational function has the
prescribed regular difference at every point of every actual normalization
fibre, including at fibres outside the finite set. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped BigOperators

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K]

private abbrev P := Proj (grade K)
private abbrev Q := LiteralSexticQuotientProj K
private abbrev N := literalOriginalAbsoluteNormalization K
private abbrev n := literalOriginalAbsoluteNormalizationToQ K
private abbrev p := literalSexticOriginalToQuotient K
private abbrev c := literalOriginalAbsoluteNormalizationToSource K

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalization_finite_sum_matches_actual_fibres
    (S : Finset (P K)) (r : Q K → (Q K).functionField) (b : P K → (P K).functionField)
    (hmatch : ∀ x ∈ S, b x - literalOriginalGenericFieldArrow K (r (p K x)) ∈
      originalBinaryProjRegularSubring K x)
    (hoff : ∀ z ∈ S, ∀ x, x ≠ z → b z ∈ originalBinaryProjRegularSubring K x)
    (hzero : ∀ x, x ∉ S → r (p K x) = 0) :
    ∃ R : (Q K).functionField, ∀ (y : Q K) (x : N K), n K x = y →
      literalOriginalGenericFieldArrow K (R - r y) ∈ originalBinaryProjRegularSubring K (c K x) := by
  classical
  let α := literalOriginalGenericFieldArrow K
  let _ : IsIso α := literalOriginalGenericFieldArrow_isIso K
  let B := ∑ z ∈ S, b z
  let R := (inv α) B
  have hr : α R = B :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (IsIso.inv_hom_id α)) B
  refine ⟨R, fun y x hx => ?_⟩
  let v := c K x
  let A := originalBinaryProjRegularSubring K v
  have hy : p K v = y :=
    ((Scheme.Hom.comp_apply (c K) (p K) x).symm.trans
      (congrArg (fun f : N K ⟶ Q K => f x)
        (literalOriginalAbsoluteNormalizationToSource_over K))).trans hx
  have hR : α (R - r y) = B - α (r (p K v)) :=
    (map_sub α.hom R (r y)).trans
      (congrArg₂ (fun a d : (P K).functionField => a - d) hr
        (congrArg (fun w => α (r w)) hy.symm))
  have hBA : B - α (r (p K v)) ∈ A := by
    by_cases hv : v ∈ S
    · have hrest : (∑ z ∈ S.erase v, b z) ∈ A :=
        A.sum_mem fun z hz =>
          hoff z (Finset.mem_of_mem_erase hz) v (Ne.symm (Finset.ne_of_mem_erase hz))
      have he : B - α (r (p K v)) =
          (∑ z ∈ S.erase v, b z) + (b v - α (r (p K v))) :=
        (congrArg (fun a => a - α (r (p K v))) (Finset.sum_erase_add S b hv).symm).trans
          (add_sub_assoc _ _ _)
      exact (congrArg (fun z : (P K).functionField => z ∈ A) he).mpr
        (A.add_mem hrest (hmatch v hv))
    · have hall : B ∈ A :=
        A.sum_mem fun z hz => hoff z hz v (fun he => hv ((congrArg (fun w : P K => w ∈ S) he).mpr hz))
      have h0 : α (r (p K v)) = 0 :=
        (congrArg (fun z => α z) (hzero v hv)).trans α.hom.map_zero
      have he : B - α (r (p K v)) = B :=
        (congrArg (fun z => B - z) h0).trans (sub_zero B)
      exact (congrArg (fun z : (P K).functionField => z ∈ A) he).mpr hall
  exact (congrArg (fun z : (P K).functionField => z ∈ A) hR).mpr hBA

end EPIPaperISexticProj
