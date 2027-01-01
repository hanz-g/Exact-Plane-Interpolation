import EPIEllipticAlgebraicGerms

/-! Impose a staircase after extending the unfiltered germs. The entire relation with the frame takes place over the larger field. -/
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

theorem lift_checked {v g : PowerSeries (PowerSeries L)} (w : LocalChange v g)
    (A : Powers) {z : ℚ} (q : 0 ≤ (z:ℝ)) (r : (z:ℝ) ≤ 1/2) (o : ℕ)
    (x : Rows L n) (t : pullFrame n v g x ∈ s.germSpan L n)
    (u : FlatJet n (rows A.a z o) (fromTop x)) :
    ∃ y : s.checked L b p A z o, s.observe L b p A z o y = pullFrame n v g x := by
  obtain ⟨y,h⟩ := s.span_le L b p t
  have d := (w.original_rows q r A.a n o _).mpr u
  have j : y ∈ s.checked L b p A z o := by
    apply (mem_readJet (rows A.a z o) (extendRows L (s.taylor b p)) y).mpr
    intro i k m
    rw [h,pullFrame_coeff]
    exact d i (Nat.le_of_lt_succ i.isLt) k m
  exact ⟨⟨y,j⟩,h⟩

end Torus

end
end EPI.Elliptic
