import EPIEllipticFilteredLift
import EPIEllipticFrameTruncation

/-! Finite unfiltered theta matching suffices to impose every original staircase below the cut. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

open PowerSeries Module
variable {D : Coble.Div} {A : Powers} {z : ℚ}

variable {n o : ℕ} {l : ℕ → ℤ}
open scoped LaurentSeries
open EPI.Incidence.Coble.SmoothingWithArcs

open LinearMap
open scoped TensorProduct Classical
namespace Torus
variable (s : Torus K D)

variable [CharZero K] (L : Type*) [Field L] [Algebra (LaurentSeries K) L]
  (b : Balanced n (n-2*(numbers D).x) l) (p : 0 < n)

def MatchesTo (n r : ℕ) (x : Rows L n) : Prop :=
  ∃ y ∈ s.germSpan L n, AgreeThrough r y x

theorem lift_truncated {v g : PowerSeries (PowerSeries L)} (w : LocalChange v g)
    (A : Powers) {z : ℚ} (q : 0 ≤ (z:ℝ)) (t : (z:ℝ) ≤ 1/2) (o : ℕ)
    (x : Rows L n) {r : ℕ} (d : A.a.toNat ≤ r)
    (m : s.MatchesTo L n r (pullFrame n v g x))
    (u : FlatJet n (rows A.a z o) (fromTop x)) :
    ∃ y : s.checked L b p A z o, AgreeThrough r (s.observe L b p A z o y)
      (pullFrame n v g x) := by
  obtain ⟨y,e,f⟩ := m
  obtain ⟨h,rfl⟩ := s.span_le L b p e
  have a := (w.original_rows q t A.a n o _).mpr u
  have j : h ∈ s.checked L b p A z o := by
    apply (mem_readJet (rows A.a z o) (extendRows L (s.taylor b p)) h).mpr
    intro i k l
    have h0 : 0 ≤ ⌊((o:ℝ)+i.val)*(z:ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
    have h1 : k < r := by unfold rows at l; omega
    rw [f i k h1,pullFrame_coeff]
    exact a i (Nat.le_of_lt_succ i.isLt) k l
  exact ⟨⟨h,j⟩,f⟩

end Torus

end
end EPI.Elliptic
