import EPI.HasseRows
import EPI.MarkedMinor

/-!
End-to-end rank certificate for the original labelled Hasse maps.
The checklist accepts rectangular matrices, arbitrary nonnegative
multiplicities, any ordering of derivative rows, and any admissible
staircase of monomials. It permits more rows than requested.
-/
namespace EPI.Hasse
open EPI.Packed PaperOnePacked PaperOneIntegerMinor PaperOneOrderedPair
open BiranII EPIShared.ActualAtSitesMatrix
set_option autoImplicit false

theorem rank_checked {p N d n : ℕ} [Fact p.Prime] (l : Layout)
    (u : ℕ → ℕ) (z : Sites) (g : Blocks) (rows : List ℕ)
    (hB : p ≤ 2^l.width) (hl : l.limit < 2^l.width) (hh : p*l.limit+1 < 2^l.width)
    (small : rows.length * ((2^l.scalar-1) * ((p-1)*(p-1))) < 2^l.width)
    (hg : admissible d g = true) (hn : (columns g).length = n)
    (hr : Matches (checkRow (2^l.width) p d N u z g) rows)
    (hc : Covered (audit l p n rows) 0 n) :
    n ≤ Module.finrank (ZMod p) (LinearMap.range
      (atSites (orders N u) (atIntegers (ZMod p) (marks N z)) d)) := by
  rw [← rank_specialize,integral_specialization]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  subst n
  let col := (columns g).get
  let cs := fun j : Fin (columns g).length =>
    pairCol (col j) (column_bound hg (List.get_mem _ j))
  have roweq (i : Fin rows.length) :
      ∃ (ri : Rows (orders N u)) (a : Fin (columns g).length → ℕ),
        rows.get i = encode (2^l.width) a ∧ (∀ j, a j ≤ (p-1)*(p-1)) ∧
        ∀ j, (a j : ZMod p) =
          ((integral (marks N z) (orders N u) d).map (Int.castRingHom (ZMod p))) ri (cs j) := by
    obtain ⟨r,h⟩ := hr (rows.get i) (List.get_mem _ i)
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    refine ⟨label r h.1.1 h.1.2,coefficient p z r ∘ col,?_,
      fun j => coefficient_le hp z r (col j),fun j => ?_⟩
    · rw [h.2,packedRow_eq hp hB z r hg,← word_ofFn,← List.map_ofFn]
      unfold col
      rw [List.ofFn_get]
    · exact coefficient_cast z r (col j) h.1.1 h.1.2 (column_bound hg (List.get_mem _ j))
  choose rs a ha hb he using roweq
  have hw : rows = List.ofFn fun i => encode (2^l.width) (a i) :=
    (List.ofFn_get rows).symm.trans (congrArg List.ofFn (funext ha))
  let A := (integral (marks N z) (orders N u) d).map (Int.castRingHom (ZMod p))
  have h := le_rank l small hl hh (A.submatrix rs cs) a hb he rows hw hc
  exact h.trans (Matrix.rank_submatrix_le A rs cs)

theorem exact_checked {p N d n : ℕ} [Fact p.Prime] (l : Layout)
    (u : ℕ → ℕ) (z : Sites) (g : Blocks) (rows : List ℕ)
    (hB : p ≤ 2^l.width) (hl : l.limit < 2^l.width) (hh : p*l.limit+1 < 2^l.width)
    (small : rows.length * ((2^l.scalar-1) * ((p-1)*(p-1))) < 2^l.width)
    (hg : admissible d g = true) (hn : (columns g).length = n)
    (hr : Matches (checkRow (2^l.width) p d N u z g) rows)
    (hc : Covered (audit l p n rows) 0 n)
    (target : min (tri d) (jetLength (orders N u)) ≤ n) :
    planeExact (orders N u) (atIntegers (ZMod p) (marks N z)) d := by
  rw [planeExact_iff_rank,rank_specialize]
  exact target.trans (rank_checked l u z g rows hB hl hh small hg hn hr hc)

theorem uniform_length (N m : ℕ) :
    jetLength (orders N (fun _ => m)) = N * tri m := by simp [jetLength,orders]

/-- The ten marks of Paper I, Appendix A.3, before reduction. -/
def ten : Sites := fun i => (i,(#[17,2,91,46,3,12,120,56,198,8] : Array ℕ).getD i 0)

/-- A four-point sample for the positive-remainder replacement. -/
def four : Sites := fun i => (i%2,i/2)

end EPI.Hasse
