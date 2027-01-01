import EPIPaperICobleWeightedGraphRowQuotientLinear

/-! The weighted polynomial space injects linearly into the finite
array of literal graph-row quotient coefficients. Its dimension is
bounded by the sum of the exact truncated quotient degree capacities.
No independence of weighted constraints is assumed. -/
noncomputable section
namespace EPI.CobleWeightedPolynomialSubspace
open EPIPaperI.CobleWBranchSeries EPI.ProductTwistCoefficientBox
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] {I : Type u} [Fintype I]

abbrev WeightedGraphRowCoefficientIndex (h q t n : ℕ) :=
  Σ j : Fin (q+1), Fin (graphRowQuotientDimension h q t n j)

def weightedGraphRowCoefficientLinear (a : I → K) (ha : Function.Injective a) (h q t : ℕ) :
    weightedPolynomialSubspace K a h q t →ₗ[K]
      (WeightedGraphRowCoefficientIndex h q t (Fintype.card I) → K) where
  toFun f x :=
    Polynomial.degreeLTEquiv K (graphRowQuotientDimension h q t (Fintype.card I) x.1)
      (weightedGraphRowQuotientLinear K a ha h q t x.1 f) x.2
  map_add' f r := by
    funext x
    change Polynomial.degreeLTEquiv K (graphRowQuotientDimension h q t (Fintype.card I) x.1)
      (weightedGraphRowQuotientLinear K a ha h q t x.1 (f+r)) x.2 = _
    simp only [map_add,Pi.add_apply]
  map_smul' c f := by
    funext x
    change Polynomial.degreeLTEquiv K (graphRowQuotientDimension h q t (Fintype.card I) x.1)
      (weightedGraphRowQuotientLinear K a ha h q t x.1 (c • f)) x.2 = _
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

theorem weightedGraphRowCoefficientLinear_injective (a : I → K) (ha : Function.Injective a) (h q t : ℕ) :
    Function.Injective (weightedGraphRowCoefficientLinear K a ha h q t) := by
  intro f r he
  have hQ (j : Fin (q+1)) :
      weightedGraphRowQuotientLinear K a ha h q t j f =
        weightedGraphRowQuotientLinear K a ha h q t j r := by
    apply (Polynomial.degreeLTEquiv K (graphRowQuotientDimension h q t (Fintype.card I) j)).injective
    funext k
    exact congrFun he ⟨j,k⟩
  have hRows : originalCanonicalGraphRows K q f.val = originalCanonicalGraphRows K q r.val := by
    funext j
    rw [weightedGraphRowQuotientLinear_readback K a ha h q t j f,
      weightedGraphRowQuotientLinear_readback K a ha h q t j r,hQ j]
  have hf := (mem_coefficientBox_iff_degree_bounds K h q f.val).mp f.property.1
  have hr := (mem_coefficientBox_iff_degree_bounds K h q r.val).mp r.property.1
  apply Subtype.ext
  exact (original_graph_canonical_rows_reconstruct K q f.val hf.1).symm.trans
    ((congrArg (originalGraphExpandedPolynomial K q) hRows).trans
      (original_graph_canonical_rows_reconstruct K q r.val hr.1))

theorem weightedPolynomialSubspace_finrank_le_graph_row_capacity
    (a : I → K) (ha : Function.Injective a) (h q t : ℕ) :
    Module.finrank K (weightedPolynomialSubspace K a h q t) ≤
      ∑ j : Fin (q+1), graphRowQuotientDimension h q t (Fintype.card I) j := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := weightedGraphRowCoefficientLinear K a ha h q t)
    (weightedGraphRowCoefficientLinear_injective K a ha h q t)
  simpa only [Module.finrank_pi,Fintype.card_sigma,Fintype.card_fin,WeightedGraphRowCoefficientIndex] using h

end EPI.CobleWeightedPolynomialSubspace
