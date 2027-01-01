import EPI.NormalOrders

/-! For a decic, all contacts away from one finite pair, plus three orders on one side and two on the other, already give 61 intersections. A nonzero binary pullback is impossible. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

def multiplicity (i : Fin 9) (b : Branch) : ℕ :=
  if b.1 = none then 4 else if b = (some i,true) then 2 else 3

theorem count (i : Fin 9) : ∑ b, multiplicity i b = 61 := by
  revert i
  decide +kernel

theorem excessive (h : F.IsHomogeneous 10) {i : Fin 9} {j : Ten} (l : ordered j = some i)
    (e : FieldOfDefinition →+* K)
    (y : ∀ k, k ≠ j → affine F ∈ markedIdeal (site (point e) k) ^ ordersOf decic k)
    (u : ell (point e) (some i,false)^3 ∣ pull (point e) F)
    (z : ell (point e) (some i,true)^2 ∣ pull (point e) F) : pull (point e) F = 0 := by
  apply exhausted_orders (k:=multiplicity i) (opens e) (pull_hom _ h)
    (by rw [count];decide)
  rintro ⟨b,v⟩
  by_cases q : b = some i
  · subst b
    cases v
    · simpa [multiplicity] using u
    simpa [multiplicity] using z
  obtain ⟨k,rfl⟩ := reordered.surjective b
  have p : k ≠ j := fun t => q (t ▸ l)
  have a : multiplicity i (ordered k,v) = ordersOf decic k := by
    have c : ordered k = none ↔ k = 0 := reordered.injective.eq_iff (b:=0)
    simp [multiplicity,c,decic,ordersOf,systemClass,q]
    split <;> rfl
  rw [a]
  exact branch_order h (y k p) (origin_divides e k v)

end
end EPI.Incidence.Coble.Normal
