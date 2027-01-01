import EPI.CuspLine

/-! The three-jet of a slow sextic times a quartic and the error term against a decic. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

open Module EPIShared.ActualAtSitesMatrix
variable {n k d : ℕ} {ι : Type} [Fintype ι]

variable {x : ι → R K} {y : ι → R L}

open EPI.Leading
variable {j ℓ : R K} {r' : R L}

theorem slow_product (b : s ∈ sections w slow) (h : g ∈ sections w quartic) :
    jetMap w decic (s*g) = lineColumn w g (top 1 (shift (w 0) s)) := by
  have d : s*g ∈ sections w relaxedTen := by
    rw [← add_slow]
    exact sections_mul (by decide) (by decide) b h
  have u := tip_data (d:=10) (m:=3) (n:=3) d
  have t := initial_mul (first_order (d:=6) (m:=1) (n:=2) b)
    (first_order (d:=4) (m:=2) (n:=1) h)
  rw [show (1:ℕ) + 2 = 3 from rfl] at t
  rw [t] at u
  exact u

theorem slow_columns (b : s ∈ sections w slow) (h : g ∈ sections w quartic)
    (k : r' ∈ sections w decic) {c : ι → L} (z : s*g - r' = ∑ i, c i • y i)
    {a d : L} (l : top 1 (shift (w 0) s) = a • coord L 0 + d • coord L 1) :
    (jets w decic y).mulVec c =
      a • lineColumn w g (coord L 0) + d • lineColumn w g (coord L 1) := by
  rw [jets_apply,← z,map_sub,(jet_zero (mem_ambient k)).mpr k,sub_zero,slow_product b h,
    l,map_add,map_smul,map_smul]

end
end EPI.Incidence.Coble.Cusp
