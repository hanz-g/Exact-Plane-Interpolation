import EPIEllipticMixedProfiles
import EPIEllipticModelDeterminants

/-! Specialize both limiting matrices to exactly the hypotheses of the elliptic estimate. -/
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

open EPI.Incidence.Coble.SmoothingWithArcs
variable {ι : Type*} {l : Filter ι} {q : ι → Coble.Div} {m : ι → ℝ}
    {u : ℝ} {n : ι → ℤ}

theorem slow_determinants {p : ι → Powers} {z : ι → ℚ}
    (h : Along l q m r (fun _ => 1))
    (b : Tendsto (fun i => (p i).b / m i) l (𝓝 β)) :
    ∀ᶠ i in l, SlowData (q i) (p i) (z i) →
      Both (q i) (p i).a ((p i).b.toNat-1) (z i) := by
  filter_upwards [h.data.pos,b.eventually (gt_mem_nhds at_centre),
    model_determinants h] with i a c e
  intro s
  apply e _ _ _ _ s.tests
  have v := s.contact.right
  have w : (↑((p i).b.toNat-1:ℕ):ℤ)+1 = (p i).b := by omega
  rw [show (↑((p i).b.toNat-1:ℕ):ℝ)+1 = (p i).b by exact_mod_cast w]
  exact ((div_lt_iff₀ a).mp c).le

end
end EPI.Elliptic
