import EPIEllipticTaperedTests

/-! Testing the unfiltered image on the tapered set suffices. No choice of a basis of curve sections enters. -/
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

def samples (A : Powers) (z : ℚ) (n o : ℕ) :=
  (s.germSpan L n).map (readSteps n (taper D A z n o))

theorem lift_samples {v g : PowerSeries (PowerSeries L)} (w : LocalChange v g)
    (A : Powers) {z : ℚ} (a : Contact A z) (o : ℕ)
    (x : Rows L n) (m : readSteps n (taper D A z n o) (pullFrame n v g x) ∈
      s.samples L A z n o)
    (u : FlatJet n (rows A.a z o) (fromTop x)) :
    ∃ y : s.checked L b p A z o, readSteps n (taper D A z n o) (s.observe L b p A z o y) =
      readSteps n (taper D A z n o) (pullFrame n v g x) := by
  obtain ⟨y,e,f⟩ := m
  obtain ⟨h,rfl⟩ := s.span_le L b p e
  have l := (w.original_rows (by linarith only [a.lower]) a.upper.le A.a n o _).mpr u
  have j : h ∈ s.checked L b p A z o := by
    apply (mem_readJet (rows A.a z o) (extendRows L (s.taylor b p)) h).mpr
    intro i k r
    have c : (k:ℤ) < taper D A z n o i := lt_of_lt_of_le r (le_max_left _ _)
    have q := congrFun f ⟨i,⟨k,Int.lt_toNat.mpr c⟩⟩
    refine q.trans ?_
    rw [readSteps_eq,pullFrame_coeff]
    exact l i (Nat.le_of_lt_succ i.isLt) k r
  exact ⟨⟨h,j⟩,f⟩

end Torus

end
end EPI.Elliptic
