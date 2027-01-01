import EPIPaperICobleWeightedGraphRowQuotients
import EPIPaperICobleWCanonicalGraphRowsLinear

/-! The true weighted graph-row quotient, after division by the
same marked product, is linear by cancellation of that nonzero
factor. This is the linear—not just set-theoretic—row bound. -/
noncomputable section
namespace EPI.CobleWeightedPolynomialSubspace
open EPIPaperI.CobleWBranchSeries
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u w
variable (K : Type u) [Field K] {I : Type w} [Fintype I]
private abbrev S (a : I → K) (h q t : ℕ) := weightedPolynomialSubspace K a h q t
private abbrev V (h q t : ℕ) (j : Fin (q+1)) :=
  Polynomial.degreeLT K (graphRowQuotientDimension h q t (Fintype.card I) j)

def weightedGraphRowQuotientLinear
    (a : I → K) (ha : Function.Injective a) (h q t : ℕ) (j : Fin (q+1)) :
    S K a h q t →ₗ[K] V K (I := I) h q t j := by
  classical
  let g := fun f : S K a h q t => (exists_weighted_graph_row_quotient K a ha h q t f j).choose
  let P := markedGraphPolynomial K a ^ (t-2*j.val)
  have hP : P ≠ 0 := pow_ne_zero _ (markedGraphPolynomial_ne_zero K a)
  have hg (f : S K a h q t) : originalCanonicalGraphRows K q f.val j=P*(g f).val :=
    (exists_weighted_graph_row_quotient K a ha h q t f j).choose_spec
  let r := originalCanonicalGraphRowsLinear K q j
  refine { toFun := g, map_add' := ?_, map_smul' := ?_ }
  · intro f k
    apply Subtype.ext
    apply mul_left_cancel₀ hP
    change P*(g (f+k)).val = P*((g f).val+(g k).val)
    rw [← hg (f+k),mul_add,← hg f,← hg k]
    exact r.map_add f.val k.val
  · intro c f
    apply Subtype.ext
    apply mul_left_cancel₀ hP
    change P*(g (c • f)).val = P*(c • (g f).val)
    rw [← hg (c • f)]
    have h := r.map_smul c f.val
    change originalCanonicalGraphRows K q (c • f.val) j =
      c • originalCanonicalGraphRows K q f.val j at h
    change originalCanonicalGraphRows K q (c • f.val) j = P*(c • (g f).val)
    rw [h,hg f]
    exact (mul_smul_comm _ _ _).symm

theorem weightedGraphRowQuotientLinear_readback
    (a : I → K) (ha : Function.Injective a) (h q t : ℕ) (j : Fin (q+1))
    (f : S K a h q t) :
    originalCanonicalGraphRows K q f.val j =
      (markedGraphPolynomial K a)^(t-2*j.val)*(weightedGraphRowQuotientLinear K a ha h q t j f).val :=
  (exists_weighted_graph_row_quotient K a ha h q t f j).choose_spec

end EPI.CobleWeightedPolynomialSubspace
