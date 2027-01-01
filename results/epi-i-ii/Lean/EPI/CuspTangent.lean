import EPI.CuspClass

/-! The prescribed first-order balance forces an impossible endpoint equality for any degree eighteen section with the indicated ninth jet. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

open EPI.Leading
variable {r : ℕ}

open EPI.Incidence.Coble.Torsion
variable {e : FieldOfDefinition →+* K}

/-- The normalizing scalar is immaterial. -/
structure Balanced (x : Point K) (ℓ : R K) : Prop where
  normalized : atStart ℓ ≠ 0
  equation : 2 * x 0 ^ 5 * atStart ℓ = pairs x ^ 2 * atEnd x ℓ

variable {ℓ g : R K}

theorem obstruction (e : FieldOfDefinition →+* K) (u : Balanced (point e) ℓ)
    (t : f ∈ sections (site (point e)) neighbour) (a : f ≠ 0)
    (s : g ∈ sections (site (point e)) relaxed) :
    top 9 g ≠ ℓ * top 8 f := by
  intro l
  have r := exhausted e (show g ∈ sections _ (systemClass 18 9 5) from s) rfl
  change (point e 0)^9 * atStart (top 9 g) =
    pairs (point e)^5 * atEnd (point e) (top 9 g) at r
  rw [l,show atStart (ℓ * top 8 f) = atStart ℓ * atStart (top 8 f) from map_mul _ _ _,
    show atEnd (point e) (ℓ * top 8 f) = atEnd (point e) ℓ * atEnd (point e) (top 8 f)
      from map_mul _ _ _] at r
  have b : point e 0 ≠ 0 := (opens e).base
  apply neighbour_gap e t a
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 5 b) u.normalized)
  calc
    _ = (point e 0)^9 * (atStart ℓ * atStart (top 8 f)) := by ring
    _ = _ := r
    _ = (pairs (point e)^2 * atEnd (point e) ℓ) *
        (pairs (point e)^3 * atEnd (point e) (top 8 f)) := by ring
    _ = _ := by rw [← u.equation,factor]; ring

end
end EPI.Incidence.Coble.Cusp
