import EPIEllipticHomogeneousNumeratorOrder

/-! Put the scalar test in the indexing used by the two-sided jet table. The unreduced order is j plus the requested multiplicity. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}

open EPI.Incidence.Coble.TwoWeights
variable {K : Type*} [Field K]
local notation "P₀" => PowerSeries K



def rowAt (v : Fin (n+1) → P₀) (j : ℕ) : P₀ :=
  if h : j < n+1 then shift 1 (-1) v (Fin.rev ⟨j,h⟩) else 0

theorem row_order {v : Fin (n+1) → P₀} {t : P₀} {s : ℕ → ℤ}
    (h : Scalar.test t 1 (fun i => (s (n-i)).toNat) v) (j : ℕ) (hj : j ≤ n) :
    t^(j+(s j).toNat) ∣ rowAt v j := by
  let i : Fin (n+1) := ⟨j,by omega⟩
  rw [rowAt,dite_eq_left i.isLt]
  have p := h i.rev
  dsimp only at p
  rw [show n-i.rev.val = j by rw [Fin.val_rev];dsimp [i];omega] at p
  exact p

theorem form_rows (l r b c : P₀) (v : Fin (n+1) → P₀) (φ : P₀ →+* R) (x y : R) :
    form φ (changeBasis l r (-b) (-c) v) x y =
      ∑ j ∈ range (n+1), ((φ l-φ b)*x + (φ r-φ c)*y)^(n-j) *
        (-(φ b*x + φ c*y))^j * φ (rowAt v j) := by
  rw [form_change_undo,← form_reverse,form,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [rowAt,dite_eq_left i.isLt]
  ring

end
end EPI.Elliptic.Homogeneous
