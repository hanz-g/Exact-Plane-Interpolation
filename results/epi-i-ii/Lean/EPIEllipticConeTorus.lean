import EPIEllipticOriginalQuotients

/-! Uniform (5.3) on the torus for every admissible slow power, labelling, line multiplier and speed. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Normal
open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)
open Module LinearMap PowerSeries EPI.Incidence.Coble.SmoothingWithArcs
open scoped LaurentSeries
variable {K : Type*} [Field K] {D : Coble.Div} {a : ℤ} {z : ℝ} {n : ℕ}

variable {m : ℝ} {b : ℕ}

theorem FullInterval.ranks (h : FullInterval D m) (t : RangeData D m a b z)
    (s : Torus K D) :
    finrank (LaurentSeries K) (s.realSpace a z (b-1) 1) = 0 ∧
    (finrank (LaurentSeries K) (s.realSpace a z b 0):ℤ) =
      (b:ℤ)-a-(numbers D).x-loss a (numbers D).x b z := by
  have hb := (t.powers h.1).2
  cases b with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one,Nat.cast_succ]
    exact (h.2 a n z t).real_ranks t.profile (by omega) s

universe u

theorem torus_full_range :
    ∃ ε > (0:ℝ), ∃ M > (0:ℝ), ∀ D m, M ≤ m → InCone D m r ε (fun _ => 1) →
      ∀ a b z, RangeData D m a b z →
      ∀ {K : Type u} [Field K] (s : Torus K D),
      finrank (LaurentSeries K) (s.realSpace a z (b-1) 1) = 0 ∧
      (finrank (LaurentSeries K) (s.realSpace a z b 0):ℤ) =
        (b:ℤ)-a-(numbers D).x-loss a (numbers D).x b z := by
  obtain ⟨ε,e,M,p,g⟩ := full_interval
  exact ⟨ε,e,M,p,fun D m l w _ _ _ t _ _ s => (g D m l w).ranks t s⟩

end
end EPI.Elliptic
