import EPI.FiveRows

/-! Assemble independently selected minors, with a different row set
and rank in each character. All row selections are from the full matrix. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
abbrev Index (u : ℤ) (l : ℕ) := Row u.toNat l ⊕ Fin 2

def testAt {u : ℤ} {l : ℕ} : Index u l → Test
  | .inl a => (tests u.toNat l).get a
  | .inr i => Test.matchAt i 0

def place {u : ℤ} {l : ℕ} (g : Fin 5) :
    Index u l → (Fin 5 × Row u.toNat l) ⊕ (Fin 5 × Fin 2)
  | .inl a => .inl (g,a)
  | .inr i => .inr (g,i)

def seed (H Q : ℕ) (u : ℤ) (l w : ℕ) : Matrix (Index u l) (Col H Q) F :=
  .of fun a ij => testEntry H u w ij.1.val ij.2.val (testAt (u := u) a)

theorem scaling (H Q : ℕ) (u : ℤ) (l w : ℕ) (g : Fin 5) (a : Index u l) (b : Col H Q) :
    roots g ^ shiftWeight w (testAt (u := u) a) *
      reduced H Q u l w (place (u := u) g a) b =
    roots g ^ weight b * seed H Q u l w a b := by
  cases a with
  | inl t => exact row_eq H u w b.1.val b.2.val g ((tests u.toNat l).get t)
  | inr i => exact row_eq H u w b.1.val b.2.val g (.matchAt i 0)

abbrev Minor (H Q : ℕ) (u : ℤ) (l w k n : ℕ) :=
  Orbit.Block (seed H Q u l w) weight 5 k n

variable {H Q l w : ℕ} {u : ℤ}

theorem rank_lower (b : Fin 5 → ℕ) (hb : ∀ k, Minor H Q u l w k.val (b k)) :
    ∑ k, b k ≤ (reduced H Q u l w).rank :=
  Orbit.assemble (seed H Q u l w) (reduced H Q u l w) weight roots
    (fun i j => roots_good.2 i j) roots_good.1 (place (u := u))
    (fun g a => roots g ^ shiftWeight w (testAt (u := u) a))
    (scaling H Q u l w) b hb

def select (u : ℤ) (l : ℕ) (r : ℕ) : Index u l :=
  if h : r < (tests u.toNat l).length then .inl ⟨r,h⟩
  else .inr ⟨(r - (tests u.toNat l).length)%2,by omega⟩

def chosen (u : ℤ) (l : ℕ) (rs : List ℕ) : List Test :=
  rs.map (fun r => testAt (u := u) (select u l r))

theorem minor_of_sub {k n : ℕ} {rs : List ℕ} (cs : Fin n → Col H Q)
    (hc : ∀ j, weight (cs j) % 5 = k)
    (h : n ≤ ((seed H Q u l w).submatrix (select u l ∘ rs.get) cs).rank) :
    Minor H Q u l w k n := by
  refine ⟨cs,hc,h.trans ?_⟩
  exact ((seed H Q u l w).submatrix _root_.id cs).rank_submatrix_le
    (select u l ∘ rs.get) _root_.id

end
end EPI.Roster.Five
