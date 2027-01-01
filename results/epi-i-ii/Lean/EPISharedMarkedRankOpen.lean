import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! A chosen minor gives a rank lower bound on its actual principal open.
The row and column embeddings are retained by coefficient base change.
This does not select a witness or identify any project-specific jet map. -/
namespace EPIShared.MarkedRankOpen

variable {R I J : Type*} [CommRing R] {r : ℕ}

def rankMinorOpen (A : Matrix I J R) (rows : Fin r ↪ I) (cols : Fin r ↪ J) :
    TopologicalSpace.Opens (PrimeSpectrum R) :=
  PrimeSpectrum.basicOpen ((A.submatrix rows cols).det)

theorem rank_ge_of_mapped_minor_ne_zero [Finite J] {F : Type*} [Field F]
    (A : Matrix I J R) (rows : Fin r ↪ I) (cols : Fin r ↪ J) (f : R →+* F)
    (h : f ((A.submatrix rows cols).det) ≠ 0) :
    r ≤ (A.map f).rank := by
  have hd : ((A.map f).submatrix rows cols).det ≠ 0 :=
    fun hz => h ((f.map_det_submatrix A rows cols).trans hz)
  have hr : ((A.map f).submatrix rows cols).rank = r :=
    (Matrix.rank_of_det_ne_zero hd).trans (Fintype.card_fin r)
  exact (le_of_eq hr.symm).trans (Matrix.rank_submatrix_le (A.map f) rows cols)

theorem rank_ge_of_mem_minorOpen [Finite J] (A : Matrix I J R) (rows : Fin r ↪ I)
    (cols : Fin r ↪ J) (p : PrimeSpectrum R) (hp : p ∈ rankMinorOpen A rows cols) :
    r ≤ (A.map (algebraMap R p.asIdeal.ResidueField)).rank := by
  apply rank_ge_of_mapped_minor_ne_zero A rows cols
  intro hz
  have hnot := (PrimeSpectrum.mem_basicOpen ((A.submatrix rows cols).det) p).mp hp
  exact hnot ((Ideal.algebraMap_residueField_eq_zero (I := p.asIdeal)).mp hz)

theorem comap_rankMinorOpen {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix I J R) (rows : Fin r ↪ I) (cols : Fin r ↪ J) :
    TopologicalSpace.Opens.comap ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩
        (rankMinorOpen A rows cols) = rankMinorOpen (A.map f) rows cols := by
  unfold rankMinorOpen
  rw [PrimeSpectrum.comap_basicOpen, f.map_det_submatrix]

theorem rankMinorOpen_dense_of_mem [IsDomain R]
    (A : Matrix I J R) (rows : Fin r ↪ I) (cols : Fin r ↪ J)
    (p : PrimeSpectrum R) (hp : p ∈ rankMinorOpen A rows cols) :
    Dense (rankMinorOpen A rows cols : Set (PrimeSpectrum R)) :=
  (rankMinorOpen A rows cols).isOpen.dense ⟨p, hp⟩

theorem mapped_minor_ne_zero_iff_extension {F L : Type*} [Field F] [Field L]
    (A : Matrix I J R) (rows : Fin r ↪ I) (cols : Fin r ↪ J)
    (f : R →+* F) (g : F →+* L) :
    (g.comp f) ((A.submatrix rows cols).det) ≠ 0 ↔ f ((A.submatrix rows cols).det) ≠ 0 := by
  constructor
  · intro h hz
    apply h
    change g (f ((A.submatrix rows cols).det)) = 0
    rw [hz, map_zero]
  · intro h hz
    apply h
    apply g.injective
    exact hz.trans (map_zero g).symm

end EPIShared.MarkedRankOpen
