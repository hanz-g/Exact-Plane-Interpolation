import EPI.CoblePosition
import EPI.BoundedSections
import EPI.CobleSweep0
import EPI.CobleSweep1
import EPI.CobleSweep2
import EPI.CobleSweep3
import EPI.CobleSweep4
import EPI.CobleSweep5
import EPI.CobleSweep6
import EPI.CobleSweep7

/-! Every positive-degree representative in Lemma 2.3 has zero kernel on the actual lifted marks, in plane polynomials and on the bounded Rees chart. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

open BiranII

theorem exhaustive : Sweep 0 1024 :=
  ((segment0.join segment1).join (segment2.join segment3)).join
    ((segment4.join segment5).join (segment6.join segment7))

variable {K : Type*} [Field K] {m : ℕ}

theorem inspect_ok (h : m < 1024) (d : deg m ≠ 0) :
    fits m ∧ (exception m ∨ passes m) := by
  have a := exhaustive m (Nat.zero_le _) h
  simp only [inspect,shape,testMask,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,d,
    false_or] at a
  exact ⟨a.1.2,a.2⟩

theorem units_iff (h : m < 1024) (d : deg m ≠ 0) :
    IsUnit (square integralSite m).det ↔ exception m = false := by
  rcases (inspect_ok h d).2 with v|v
  · rw [v]
    have l : red (square integralSite m).det = 0 := (det_map mod13 m).trans (special v).1
    simp [unit_iff,l]
  have a := unit_test v
  have b := (a.map red).ne_zero
  rw [det_map mod13] at b
  exact ⟨fun _ => Bool.eq_false_iff.mpr (fun q => b (special q).1),fun _ => a⟩

theorem all_det (e : FieldOfDefinition →+* K) (h : m < 1024) (d : deg m ≠ 0) :
    (square (site (point e)) m).det ≠ 0 := by
  rcases (inspect_ok h d).2 with v|v
  · exact lift_det mod169 (special v).2 e
  exact lift_det mod13 (pivots_det (M:=square _ m) v) e

theorem no_sections (e : FieldOfDefinition →+* K) (h : m < 1024) (d : deg m ≠ 0) :
    planeDim (orders m) (site (point e)) (deg m+1) = 0 :=
  full (inspect_ok h d).1 (all_det e h d)

theorem no_polynomial (e : FieldOfDefinition →+* K) (h : m < 1024) (d : deg m ≠ 0) :
    EPI.PolynomialJet.system (orders m) (site (point e)) (deg m) = ⊥ := by
  rw [← EPI.PolynomialJet.image_system,
    Submodule.finrank_eq_zero.mp (show Module.finrank K
      (LinearMap.ker (atSites (orders m) (site (point e)) (deg m+1))) = 0 from no_sections e h d),
    Submodule.map_bot]

open EPI.MarkedCenter EPI.ChartExtension

theorem no_bounded [CharZero K] (e : FieldOfDefinition →+* K) (h : m < 1024) (d : deg m ≠ 0) :
    letI := EPI.SheafSection.scalars (sheaf (orders m) (site (point e)))
      (coefficient (center (site (point e)))) K
    Module.finrank K (boundedSections (orders m) (site (point e)) (deg m)) = 0 :=
  (bounded_dimension _ _ _ (sites_injective e)).trans (no_sections e h d)

end
end EPI.Incidence.Coble
