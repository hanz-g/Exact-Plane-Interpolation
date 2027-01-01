import EPIEllipticFullSpeedRanks

/-! The precise meaning of uniformity in a neighbourhood of an integral direction, for a general property. -/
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

def InCone (D : Coble.Div) (m d ε : ℝ) (w : Ten → ℝ) : Prop :=
  |(D.1:ℝ)/m-d| < ε ∧ ∀ j, |(D.2 j:ℝ)/m-w j| < ε

def ConeEventually (P : Coble.Div → ℝ → Prop) (d : ℝ) (w : Ten → ℝ) : Prop :=
  ∃ ε > (0:ℝ), ∃ M > (0:ℝ), ∀ D m, M ≤ m → InCone D m d ε w → P D m

theorem cone_of_sequences {P : Coble.Div → ℝ → Prop} {d : ℝ} {w : Ten → ℝ}
    (h : ∀ (q : ℕ → Coble.Div) (m : ℕ → ℝ), Along atTop q m d w →
      ∀ᶠ i in atTop, P (q i) (m i)) :
    ConeEventually P d w := by
  by_contra nh
  unfold ConeEventually at nh
  push Not at nh
  choose q m a b c using fun i : ℕ =>
    nh (1 / ((i:ℝ)+1)) (by positivity) (i+1) (by positivity)
  have t : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun i => le_trans (le_add_of_nonneg_right zero_le_one) (a i))
      tendsto_natCast_atTop_atTop
  have f : ∀ (u : ℕ → ℝ) (x : ℝ), (∀ i, |u i-x| < 1/((i:ℝ)+1)) →
      Tendsto u atTop (𝓝 x) := by
    intro u x l
    rw [Metric.tendsto_nhds]
    intro ε e
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds e)] with i g
    rw [Real.dist_eq]
    exact (l i).trans g
  have y : Along atTop q m d w :=
    ⟨t, f _ _ (fun i => (b i).1), fun j => f _ _ (fun i => (b i).2 j)⟩
  obtain ⟨i,g⟩ := (h q m y).exists
  exact c i g

end
end EPI.Elliptic
