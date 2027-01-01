import EPI.ContactInjection

/-! A polynomial matrix may acquire additional kernel at zero. The
generic source bound needs only a linear family of plane forms with
the same number of coefficients, even before proving independence. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
open EPIShared.ActualAtSitesMatrix EPIShared.MarkedRankOpen
open Module Matrix LinearMap BiranII
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

def atParam (A : Matrix I J K[X]) (r : K) := A.map (evalRingHom r)

omit [Fintype I] [Fintype J] in
theorem somewhere [Infinite K] (p : K[X]) (h : p.eval 0 ≠ 0) :
    ∃ r : K, r ≠ 0 ∧ p.eval r ≠ 0 := by
  by_contra! f
  have z : X*p = 0 := by
    apply Polynomial.funext
    intro r
    rw [eval_mul,eval_X,eval_zero]
    by_cases e : r = 0
    · rw [e,zero_mul]
    rw [f r e,mul_zero]
  exact h (by rw [(mul_eq_zero.mp z).resolve_left X_ne_zero,eval_zero])

theorem specialize_nullity [Infinite K] (A : Matrix I J K[X]) :
    ∃ r : K, r ≠ 0 ∧
    finrank K (ker (atParam A r).mulVecLin) ≤ finrank K (ker (atParam A 0).mulVecLin) := by
  obtain ⟨rows,cols,h⟩ := (le_rank_iff_minor A (evalRingHom 0)).mp le_rfl
  obtain ⟨r,ne,g⟩ := somewhere _ h
  have t : (atParam A 0).rank ≤ (atParam A r).rank :=
    (le_rank_iff_minor A (evalRingHom r)).mpr ⟨rows,cols,g⟩
  have a := (atParam A r).mulVecLin.finrank_range_add_finrank_ker
  have b := (atParam A 0).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin] at a b
  exact ⟨r,ne,by omega⟩

omit [Fintype I] [Fintype J] in
theorem source_bound {ι : Type*} [Fintype ι] {d : ℕ} (n : ι → ℕ) (p : ι → K × K)
    (f : (BasisIndex d → K) →ₗ[K] Lower K (d+1)) :
    genericDim n (d+1) ≤ finrank K (ker ((atSites n p (d+1)).comp f)) := by
  have g := Submodule.finrank_mono (range_comp_le_range f (atSites n p (d+1)))
  have h := ((atSites n p (d+1)).comp f).finrank_range_add_finrank_ker
  rw [finrank_pi,card_column] at h
  have z := rank_le_genericRank n p (d+1)
  unfold genericDim
  omega

theorem degenerate [Infinite K] {ι : Type*} [Fintype ι] {d : ℕ} (n : ι → ℕ)
    (p : K → ι → K × K) (A : Matrix I (BasisIndex d) K[X])
    (f : K → (BasisIndex d → K) →ₗ[K] Lower K (d+1))
    (h : ∀ r, r ≠ 0 → ∀ v, atSites n (p r) (d+1) (f r v) = 0 →
      (atParam A r).mulVecLin v = 0) :
    genericDim n (d+1) ≤ finrank K (ker (atParam A 0).mulVecLin) := by
  obtain ⟨r,nz,g⟩ := specialize_nullity A
  refine (source_bound n (p r) (f r)).trans (le_trans (Submodule.finrank_mono ?_) g)
  intro v hv
  exact mem_ker.mpr (h r nz v (mem_ker.mp hv))

end
end EPI.Roster.Direct
