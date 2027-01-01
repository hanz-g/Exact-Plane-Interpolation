import BiranIIOpenSelect
import BiranIIArcs

/-! Clear denominators simultaneously on any finite product.
    Only values on the chosen open are used, so generators of the
    affine coordinate ring need not be independent. -/
namespace BiranII
open MvPolynomial
noncomputable section
universe u
variable {K A B : Type u} {ι : Type*} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

theorem clear_coordinate (c : A) [IsLocalization.Away c B] (P : CoordRing K B ι) :
    ∃ D N : CoordRing K A ι, ∀ q : ι → B →ₐ[K] K,
      chartEval id (contractPoint A ∘ q) D ≠ 0 ∧
      chartEval id q P * chartEval id (contractPoint A ∘ q) D =
        chartEval id (contractPoint A ∘ q) N := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    refine ⟨1,C r,fun q => ?_⟩
    rw [map_one,mul_one]
    exact ⟨one_ne_zero,(aeval_C _ _).trans (aeval_C _ _).symm⟩
  | add f g hf hg =>
    obtain ⟨D,N,hD⟩ := hf
    obtain ⟨E,M,hE⟩ := hg
    refine ⟨D*E,N*E+M*D,fun q => ?_⟩
    rw [map_mul,map_add,map_add,map_mul,map_mul,← (hD q).2,← (hE q).2]
    exact ⟨mul_ne_zero (hD q).1 (hE q).1,by ring⟩
  | mul_X f z hf =>
    obtain ⟨D,N,hD⟩ := hf
    rcases z with ⟨i,b⟩
    let t := IsLocalization.Away.sec c b
    refine ⟨D * X (i,c) ^ t.2,N * X (i,t.1),fun q => ?_⟩
    have ht : q i b * (contractPoint A (q i) c) ^ t.2 = contractPoint A (q i) t.1 := by
      change q i b * (q i (algebraMap A B c)) ^ t.2 = q i (algebraMap A B t.1)
      rw [← map_pow,← map_mul,← map_pow]
      exact congrArg (q i) (IsLocalization.Away.sec_spec c b)
    rw [map_mul,map_pow,map_mul,map_mul,chart_eval_x,chart_eval_x,chart_eval_x,
      mul_mul_mul_comm,(hD q).2]
    exact ⟨mul_ne_zero (hD q).1 (pow_ne_zero _ (contract_nonzero c (q i))),
      congrArg _ ht⟩

end
end BiranII
