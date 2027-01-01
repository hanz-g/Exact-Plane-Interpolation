import EPISharedMarkedRankOpen
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Rank loci of a labelled matrix, including size zero. The lower bound is
detected by actual rows and columns. All base changes keep these indices.
-/

namespace EPIShared.MarkedRankOpen
open Module
open scoped Matrix
set_option autoImplicit false

variable {I J R S F : Type*} [CommRing R] [CommRing S] [Field F] {r : ℕ}

private theorem selectIndependent {V : Type*} [AddCommGroup V] [Module F V] [Finite I]
    (v : I → V) (h : r ≤ finrank F (Submodule.span F (Set.range v))) :
    ∃ e : Fin r ↪ I, LinearIndependent F (v ∘ e) := by
  classical
  obtain ⟨κ, a, ha, span, ind⟩ := exists_linearIndependent' F v
  let _ : Finite κ := Finite.of_injective a ha
  let _ := Fintype.ofFinite κ
  have hr : Fintype.card (Fin r) ≤ Fintype.card κ := by
    rw [Fintype.card_fin, ← finrank_span_eq_card ind, span]
    exact h
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le hr
  exact ⟨b.trans ⟨a, ha⟩, ind.comp b b.injective⟩

/-- Extract a square nonsingular submatrix, even when the input is rectangular. -/
theorem exists_minor_of_le_rank [Finite I] [Finite J] (B : Matrix I J F)
    (h : r ≤ B.rank) :
    ∃ (rows : Fin r ↪ I) (cols : Fin r ↪ J), (B.submatrix rows cols).det ≠ 0 := by
  obtain ⟨rows, hr⟩ := selectIndependent B.row
    (h.trans_eq B.finrank_span_range_row.symm)
  let M := B.submatrix rows id
  have hr' : LinearIndependent F M.row := hr
  have hm : M.rank = r := hr'.rank_matrix.trans (Fintype.card_fin r)
  obtain ⟨cols, hc⟩ := selectIndependent (F := F) (r := r) M.col
    (by rw [Matrix.finrank_span_range_col, hm])
  have hi : LinearIndependent F (B.submatrix rows cols).col := hc
  exact ⟨rows, cols, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hi)).ne_zero⟩

/-- No restriction on the characteristic of the field of evaluation. -/
theorem le_rank_iff_minor [Finite I] [Finite J] (A : Matrix I J R) (f : R →+* F) :
    r ≤ (A.map f).rank ↔
      ∃ (rows : Fin r ↪ I) (cols : Fin r ↪ J), f (A.submatrix rows cols).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨rows, cols, hd⟩ := exists_minor_of_le_rank (A.map f) h
    exact ⟨rows, cols, by rw [f.map_det_submatrix]; exact hd⟩
  · rintro ⟨rows, cols, hd⟩
    exact rank_ge_of_mapped_minor_ne_zero A rows cols f hd

/-- Union of all open minor charts. -/
def rankLocus (A : Matrix I J R) (r : ℕ) : TopologicalSpace.Opens (PrimeSpectrum R) :=
  ⨆ (rows : Fin r ↪ I) (cols : Fin r ↪ J), rankMinorOpen A rows cols

theorem mem_rankLocus [Finite I] [Finite J] (A : Matrix I J R) (p : PrimeSpectrum R) :
    p ∈ rankLocus A r ↔ r ≤ (A.map (algebraMap R p.asIdeal.ResidueField)).rank := by
  rw [le_rank_iff_minor]
  simp only [rankLocus, TopologicalSpace.Opens.mem_iSup, rankMinorOpen,
    PrimeSpectrum.mem_basicOpen, ne_eq, Ideal.algebraMap_residueField_eq_zero]

/-- The full rank condition commutes with every coefficient change, without
a flatness or dominance assumption. -/
theorem comap_rankLocus (f : R →+* S) (A : Matrix I J R) (r : ℕ) :
    TopologicalSpace.Opens.comap ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩
      (rankLocus A r) = rankLocus (A.map f) r := by
  ext p
  change PrimeSpectrum.comap f p ∈ rankLocus A r ↔ p ∈ rankLocus (A.map f) r
  simp only [rankLocus, TopologicalSpace.Opens.mem_iSup, rankMinorOpen,
    PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    f.map_det_submatrix]

theorem rank_map_extension [Finite I] [Finite J] {L : Type*} [Field L] (A : Matrix I J R)
    (f : R →+* F) (g : F →+* L) :
    (A.map (g.comp f)).rank = (A.map f).rank := by
  have h (k : ℕ) : k ≤ (A.map (g.comp f)).rank ↔ k ≤ (A.map f).rank := by
    simp only [le_rank_iff_minor, mapped_minor_ne_zero_iff_extension]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

end EPIShared.MarkedRankOpen
