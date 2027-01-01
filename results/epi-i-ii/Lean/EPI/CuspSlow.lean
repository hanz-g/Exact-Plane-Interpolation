import EPI.CuspLine

/-! The old slow sextic is unique. A generic sextic with its prescribed actual orders can always be normalized to the old equation. -/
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

theorem slow_mem (u : Actual v J j) : j ∈ sections v slow := by
  obtain ⟨d,h⟩ := mem_sections.mp u.mem
  refine mem_sections.mpr ⟨d,fun i => Ideal.pow_le_pow_right ?_ (h i)⟩
  by_cases s : i = 0 <;> simp [J,ordersOf,slow,systemClass,s]

theorem slow_linear (u : Actual w slow s) :
    top 1 (shift (w 0) s) ≠ 0 := (u.order 0).initial

variable [CharZero K] [IsAlgClosed K]

theorem slow_one (e : FieldOfDefinition →+* K) :
    finrank K (sections (site (point e)) slow) = 1 := by
  obtain ⟨j,t,q⟩ := marked_equation e
  have d : pair slow J < 0 := by simp [pair,J,slow,systemClass,Fin.sum_univ_succ]
  have y := degree_zero_bound (site (point e)) (show (slow-J).1 = 0 by decide)
  have b : Effective (site (point e)) slow := ⟨by decide,j,slow_mem t,t.nz⟩
  have l := h0_positive.mpr b
  rw [← h0_eq (by decide : 0 ≤ slow.1)]
  rw [← t.fixed (sites_injective e) q d] at y
  omega

theorem slow_normalize (t : MarkedPair p (site (point e)) w)
    (u : Actual (site (point e)) J j) (h : Actual w slow s) :
    ∃ c : L, c ≠ 0 ∧ Coeff p j (c • s) ∧
      (c • s) ∈ sections w slow ∧ top 1 (shift (w 0) (c • s)) ≠ 0 := by
  obtain ⟨c,b,k⟩ := lift_one t (slow_one e) (slow_mem u) u.nz h.mem h.nz
  refine ⟨c,b,k,(sections w slow).smul_mem _ h.mem,?_⟩
  rw [map_smul,map_smul]
  exact smul_ne_zero b (slow_linear h)

end
end EPI.Incidence.Coble.Cusp
