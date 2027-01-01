import EPI.TorsionMarks

/-! When a compatible column lies in the generic image but not the special image, the generic rank is strictly larger. No smoothness of the base or DVR assumption is needed. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]
open Matrix EPIShared.MarkedRankOpen
variable {p : Place S K L} {ι τ : Type*} [Fintype ι] [Fintype τ]
    {A : Matrix τ ι K} {B : Matrix τ ι L}

theorem Entries.rank_le (h : Entries p A B) : A.rank ≤ B.rank := by
  choose a s t using h
  let M : Matrix τ ι S := Matrix.of a
  have e : M.map p.special = A := Matrix.ext s
  have g : M.map p.generic = B := Matrix.ext t
  obtain ⟨i,j,n⟩ := (le_rank_iff_minor M p.special).mp (le_of_eq (congrArg Matrix.rank e.symm))
  rw [← g]
  exact (le_rank_iff_minor M p.generic).mpr ⟨i,j,(show Related p _ _ from
    ⟨(M.submatrix i j).det,rfl,rfl⟩).ne n⟩

def appendColumn (A : Matrix τ ι K) (u : τ → K) : Matrix τ (Option ι) K :=
  Matrix.of fun i j => Option.elim j (u i) (A i)

variable {u : τ → K} {z : τ → L}

theorem strict_column (l : u ∉ LinearMap.range A.mulVecLin) :
    A.rank < (appendColumn A u).rank := by
  rw [← finrank_span_range_col,← finrank_span_range_col (appendColumn A u)]
  rw [range_mulVecLin] at l
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono ?_) ?_
  · rintro _ ⟨j,rfl⟩
    exact ⟨some j,rfl⟩
  · intro h
    exact l (h (Submodule.subset_span ⟨none,rfl⟩))

theorem column_bound (l : z ∈ LinearMap.range B.mulVecLin) :
    (appendColumn B z).rank ≤ B.rank := by
  rw [← finrank_span_range_col,← finrank_span_range_col B]
  rw [range_mulVecLin] at l
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨(_|j),rfl⟩
  · exact l
  exact Submodule.subset_span ⟨j,rfl⟩

theorem Entries.rank_jump (h : Entries p A B) (w : ∀ i, Related p (u i) (z i))
    (l : u ∉ LinearMap.range A.mulVecLin) (r : z ∈ LinearMap.range B.mulVecLin) :
    A.rank < B.rank := by
  have b : Entries p (appendColumn A u) (appendColumn B z) := by
    rintro i (_|j)
    · exact w i
    exact h i j
  exact (strict_column l).trans_le (b.rank_le.trans (column_bound r))

end
end EPI.Incidence.Coble.Torsion
