import EPI.OrbitRows

/-! Each checked left inverse proves the rank contribution of a specified
character for the original Hasse map at the orbit representatives. -/
namespace EPI.Orbit
open EPI.Packed EPI.Hasse PaperOnePacked PaperOneIntegerMinor PaperOneOrderedPair
open BiranII EPIShared.ActualAtSitesMatrix
set_option autoImplicit false

theorem block_checked {p N d n q k l s : ℕ} [Fact p.Prime] (a0 : Layout)
    (u : ℕ → ℕ) (z : Sites) (g : Strips) (rows : List ℕ)
    (hB : p ≤ 2^a0.width) (hl : a0.limit < 2^a0.width) (hh : p*a0.limit+1 < 2^a0.width)
    (small : rows.length * ((2^a0.scalar-1) * ((p-1)*(p-1))) < 2^a0.width)
    (hg : allowed l q k d s g = true) (hn : (entries l g).length = n)
    (hr : Matches (checkOrbitRow l (2^a0.width) p s N u z g) rows)
    (hc : Covered (audit a0 p n rows) 0 n) :
    Block (actual (orders N u) (atIntegers (ZMod p) (marks N z)) d) (weight q) l k n := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  subst n
  let col := (entries l g).get
  let cs := fun j : Fin (entries l g).length =>
    pairCol (col j) ((entry_bound hg (List.get_mem _ j)).1)
  have roweq (i : Fin rows.length) :
      ∃ (ri : Rows (orders N u)) (a : Fin (entries l g).length → ℕ),
        rows.get i = encode (2^a0.width) a ∧ (∀ j, a j ≤ (p-1)*(p-1)) ∧
        ∀ j, (a j : ZMod p) =
          ((integral (marks N z) (orders N u) d).map (Int.castRingHom (ZMod p))) ri (cs j) := by
    obtain ⟨r,h⟩ := hr (rows.get i) (List.get_mem _ i)
    simp only [checkOrbitRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    refine ⟨label r h.1.1 h.1.2,coefficient p z r ∘ col,?_,
      fun j => coefficient_le hp z r (col j),fun j => ?_⟩
    · rw [h.2,rowWord_eq hp hB z r hg,← word_ofFn,← List.map_ofFn]
      unfold col
      rw [List.ofFn_get]
    · exact coefficient_cast z r (col j) h.1.1 h.1.2 ((entry_bound hg (List.get_mem _ j)).1)
  choose rs a ha hb he using roweq
  have hw : rows = List.ofFn fun i => encode (2^a0.width) (a i) :=
    (List.ofFn_get rows).symm.trans (congrArg List.ofFn (funext ha))
  let A := (integral (marks N z) (orders N u) d).map (Int.castRingHom (ZMod p))
  have h := le_rank a0 small hl hh (A.submatrix rs cs) a hb he rows hw hc
  refine ⟨cs,fun j => ?_,?_⟩
  · rw [weight,show cs j = pairCol (col j) (entry_bound hg (List.get_mem _ j)).1 from rfl,
      expX,expY]
    exact (entry_bound hg (List.get_mem _ j)).2
  · rw [actual,integral_specialization]
    exact h.trans (Matrix.rank_submatrix_le (A.submatrix _root_.id cs) rs _root_.id)

end EPI.Orbit
