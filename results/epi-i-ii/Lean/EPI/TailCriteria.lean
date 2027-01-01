import EPI.TailLimit

/-! I, Proposition 12.1 reduced to the stated slow and fast tests and construction of a common divided limit. CheckedAt targets the existing universal jet matrix. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

structure Criteria (d m : ℤ) where
  Slow : ℤ → ℤ → ℚ → Prop
  Fast : ℤ → ℤ → ℚ → Prop
  short : ∀ {a b z}, Parameters d m a b z → ShortSpan d m b → Slow a b z
  separated : ∀ {a b z a' b' z'}, Parameters d m a b z → Parameters d m a' b' z' →
    Span d m b → Span d m b' → 2 ≤ |b-b'| → |b-b'| ≤ 37 → Slow a b z ∨ Slow a' b' z'
  window : ∀ {a b z}, Parameters d m a b z → Window d m a b z → Fast a b z
  assemble : ∀ {a b z}, Parameters d m a b z → Slow a b z → Fast a b z →
    Nonempty (Limit d m a b z)

variable {d m a b : ℤ} {z : ℚ}

theorem Criteria.accept (c : Criteria d m) (p : Parameters d m a b z)
    (i : c.Slow a b z) (j : c.Fast a b z) : sections d m ≤ H d m := by
  obtain ⟨t⟩ := c.assemble p i j
  exact t.bound p.residual

theorem Criteria.single (c : Criteria d m) (q : Single d m) : sections d m ≤ H d m := by
  obtain ⟨a,b,z,p,h⟩ := q
  exact c.accept p.toParameters (c.short p.toParameters h) (c.window p.toParameters p.window)

theorem Criteria.pair (c : Criteria d m) (q : Pair d m) : sections d m ≤ H d m := by
  obtain ⟨a,b,z,a',b',z',p,u,i,j,g,e⟩ := q
  rcases c.separated p.toParameters u.toParameters i j g e with r|r
  · exact c.accept p.toParameters r (c.window p.toParameters p.window)
  · exact c.accept u.toParameters r (c.window u.toParameters u.window)

open EPI.Roster.Five

def GeometricInput (m : ℕ) := ∀ d : ℕ, Strip d m → Nonempty (Criteria d m)

theorem checked_of_bound {M : ℕ} (a : ∀ D : ℕ, Strip D M → sections D M ≤ H D M) :
    CheckedAt M := by
  intro D s
  have t := a D s
  rw [sections,H,Int.toNat_natCast,Int.toNat_natCast] at t
  change _ ≤ (χ D M).toNat
  omega

theorem tail_checked {M : ℕ} (l : 60000 ≤ M) (a : GeometricInput M) : CheckedAt M := by
  apply checked_of_bound
  intro D s
  obtain ⟨c⟩ := a D s
  exact (uniform s (by exact_mod_cast l)).elim c.single c.pair

theorem tail_exact (K : Type*) [Field K] [CharZero K] {D M : ℕ}
    (s : Strip D M) (l : 60000 ≤ M) (a : GeometricInput M) :
    BiranII.genericExact K (fun _ : Fin 10 => M) (D+1) := (tail_checked l a).exact s K

end
end EPI.Tail
