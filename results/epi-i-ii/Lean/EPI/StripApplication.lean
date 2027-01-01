import EPI.IntervalOpen
import EPI.GrowthApplications

/-! Consequences over arbitrary characteristic-zero fields for the interpolation
problem and simultaneous replacements in Part II. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open EPIShared.ActualAtSitesMatrix BiranII EPI.TenSmall EPI.Roster.Direct
variable {K : Type*} [Field K] {p : Fin 10 → K × K} {lo hi d m : ℕ}
open EPI.Blocks EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension

theorem RangeFacts.mixed (a : RangeFacts hi p) (lt : m < hi) (z : Strip d m)
    {D : ℕ} {n : Fin 10 → ℕ} (g : Extends d m D n) :
    planeExact n p (D+1) ∧
      (letI := SheafSection.scalars (sheaf n p) (coefficient (center p)) K
       finrank K (boundedSections n p D) = tri (D+1) - jetLength n) := by
  have b := extend_mixed (a.strip _ _ lt z) g
  exact ⟨b,(bounded_dimension _ p D a.inj).trans b⟩

theorem RangeFacts.drop (a : RangeFacts hi p) (lt : m < hi) (hs : χ d m = 0)
    (i : Fin 10) : planeDim (lowerAt (orders m) i (m-1)) p (d+1) = m := by
  obtain ⟨mp,_,_⟩ := Sextic.bounds (Int.natCast_nonneg d) (Int.natCast_nonneg m) hs
  have h : m-1+1 = m := by omega
  exact (lower_one p i (m-1) h.symm (a.square _ _ lt hs).1).trans h

theorem Interval.square_all (a : Interval 1 hi) (lt : m < hi) (hs : χ d m = 0) :
    ExactAll (orders m) := by
  obtain ⟨_,⟨p,hp⟩,b⟩ := a.facts ℚ
  intro D
  cases D with
  | zero => exact zero_test _
  | succ k => exact primeTest_of_planeExact (at_cutoff (((b p hp).square d m lt hs).2 k))

theorem Interval.square_scaled (a : Interval 1 hi) (lt : m < hi) (hs : χ d m = 0) (j : ℕ) :
    ExactAll (fun _ : Fin (9^j*10) => m) := scaled (a.square_all lt hs) j

variable [CharZero K]

/-- Replace any single outer condition, leaving the remaining ones unchanged. -/
theorem Interval.replace_square (a : Interval 1 hi) (lt : m < hi) (hs : χ d m = 0)
    {α : Type*} [Fintype α] (n : α → ℕ) (D : ℕ)
    (ho : genericExact K (Sum.elim n (fun _ : Unit => d+1)) (D+1)) :
    genericExact K (Sum.elim n (orders m)) (D+1) := by
  have eq : tri (d+1) = jetLength (orders m) := by
    rw [length_eq];rw [χ_nat] at hs;omega
  have hc : critical (jetLength (orders m)) (d+1) :=
    ⟨eq.le,by rw [tri_step (d+1),eq];omega⟩
  have g (e : ℕ) := (genericExact_iff_primeTest (K := K) (orders m) e).mpr
    (a.square_all lt hs e)
  exact generic_replacement n _ D hc (g _) (g _) ho (fun bad => (eq.not_lt bad).elim)

/-- Simultaneous replacement with independently chosen square multiplicities.
No upper corner of the outer system is needed. -/
theorem Interval.square_blocks (a : Interval 1 hi)
    {α : Type*} [Fintype α] (t w : α → ℕ) (D : ℕ)
    (lt : ∀ i, w i < hi) (hs : ∀ i, χ (t i) (w i) = 0)
    (ho : genericExact K (fun i => t i+1) D) :
    genericExact K (allOrders (J := fun _ => Fin 10) (fun i => orders (w i))) D := by
  classical
  apply zero_blocks (fun i => t i+1) _ D K _ _ ho
  · intro i
    have e := hs i
    rw [length_eq];rw [χ_nat] at e;omega
  · exact fun i => a.square_all (lt i) (hs i) _

end
end EPI.Roster.Five
