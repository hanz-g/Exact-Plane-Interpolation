import EPI.RankLocus
import EPISharedActualAtSitesUniversalMatrix
import BiranIIFinitePlane

/-!
The integral matrix and the concrete Hasse jet maps of Papers I and II.

The cutoff d indexes layers 0,…,d−1. For a plane linear system in degree D
use d = D+1. A jet of order zero contributes the empty set of rows.
-/
namespace EPIShared.ActualAtSitesMatrix
open BiranII LinearMap Module MarkedRankOpen
noncomputable section
set_option autoImplicit false

variable {K L ι : Type*} [Field K] [Field L]

/-- Pack the degree and the first exponent in a single column label. -/
def packSource (K : Type*) [Field K] (d : ℕ) : Lower K d ≃ₗ[K] (Column d → K) :=
  (LinearEquiv.piCurry K (fun (j : Fin d) (_ : Fin (j.val+1)) => K)).symm

/-- The first row index is the original label of the marked point. -/
def packTarget (K : Type*) [Field K] (n : ι → ℕ) : Targets K n ≃ₗ[K] (Row n → K) :=
  (LinearEquiv.piCongrRight (fun i => packSource K (n i))).trans
    (LinearEquiv.piCurry K (fun i (_ : Column (n i)) => K)).symm

theorem card_column (d : ℕ) : Fintype.card (Column d) = tri d := by
  rw [← finrank_pi ℚ, ← (packSource ℚ d).finrank_eq, lower_dimension]

theorem card_row [Fintype ι] (n : ι → ℕ) : Fintype.card (Row n) = jetLength n := by
  rw [← finrank_pi ℚ, ← (packTarget ℚ n).finrank_eq, target_dimension]

/-- The numerator polynomials have integral coefficients. -/
theorem universalMatrix_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (n : ι → ℕ) (d : ℕ) :
    (universalMatrix A n d).map (MvPolynomial.map f) = universalMatrix B n d := by
  ext i j : 1
  simp only [universalMatrix, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow,
    MvPolynomial.map_X, map_natCast]

/-- The integer point of evaluation sends both coordinates of each label to
their original values. The field need not contain the rationals. -/
def specialize (p : ι → K × K) : MvPolynomial (ι × Bool) ℤ →+* K :=
  (MvPolynomial.eval (components p)).comp (MvPolynomial.map (Int.castRingHom K))

theorem specialize_matrix (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    (universalMatrix ℤ n d).map (specialize p) =
      (universalMatrix K n d).map (MvPolynomial.eval (components p)) := by
  rw [← universalMatrix_map (Int.castRingHom K), Matrix.map_map]
  rfl

theorem specialize_mulVecLin (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    ((universalMatrix ℤ n d).map (specialize p)).mulVecLin =
      (packTarget K n).toLinearMap.comp
        ((atSites n p d).comp (packSource K d).symm.toLinearMap) := by
  rw [specialize_matrix]
  apply LinearMap.ext
  intro c
  exact universalMatrix_mulVec_atSites n p d ((packSource K d).symm c)

theorem rank_specialize (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    ((universalMatrix ℤ n d).map (specialize p)).rank =
      finrank K (range (atSites n p d)) := by
  rw [← Matrix.finrank_range_mulVecLin, specialize_mulVecLin, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (packSource K d).symm.range]
  exact ((packTarget K n).submoduleMap _).finrank_eq.symm

theorem rank_add_planeDim (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    ((universalMatrix ℤ n d).map (specialize p)).rank + planeDim n p d = tri d := by
  rw [rank_specialize, planeDim, finrank_range_add_finrank_ker, lower_dimension]

variable [Fintype ι]

theorem planeExact_iff_rank (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    planeExact n p d ↔ min (tri d) (jetLength n) ≤
      ((universalMatrix ℤ n d).map (specialize p)).rank := by
  have h := rank_add_planeDim n p d
  have hl := space_lower n p d
  unfold planeExact
  omega

theorem planeExact_iff_minor (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    planeExact n p d ↔
      ∃ (rows : Fin (min (tri d) (jetLength n)) ↪ Row n)
        (cols : Fin (min (tri d) (jetLength n)) ↪ Column d),
        specialize p ((universalMatrix ℤ n d).submatrix rows cols).det ≠ 0 := by
  rw [planeExact_iff_rank, le_rank_iff_minor]

/-- Point coordinates for an unchanged marking after a field extension. -/
def extendPoints (f : K →+* L) (p : ι → K × K) : ι → L × L :=
  fun i => (f (p i).1, f (p i).2)

omit [Fintype ι] in
theorem specialize_extend (f : K →+* L) (p : ι → K × K) :
    specialize (extendPoints f p) = f.comp (specialize p) := by
  ext i
  · simp [specialize]
  · rcases i with ⟨i, b⟩
    cases b <;> simp [specialize, components, extendPoints]

theorem planeDim_extend (f : K →+* L) (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    planeDim n (extendPoints f p) d = planeDim n p d := by
  have he := rank_add_planeDim n (extendPoints f p) d
  rw [specialize_extend, rank_map_extension] at he
  exact Nat.add_left_cancel (he.trans (rank_add_planeDim n p d).symm)

end
end EPIShared.ActualAtSitesMatrix
