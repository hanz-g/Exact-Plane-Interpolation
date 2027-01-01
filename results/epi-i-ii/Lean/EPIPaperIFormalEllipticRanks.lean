import EPIEllipticFormalRanks

/-! I (5.3) for the full Tate matrices in the mixed sequence, after arbitrary specialization. -/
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

open PowerSeries Module LinearMap EPI.Incidence.Coble.SmoothingWithArcs
variable {D : Coble.Div} {P : Powers} {Z : ℚ} {S : Type*} [Field S]

def RankPair (K S : Type*) [Field K] [Field S] (D : Coble.Div) (P : Powers) (z : ℚ) :=
  ∀ (c : TateData K D (P.b.toNat-1)) (f : PowerSeries K →+* S),
    finrank S (ker (shortTest c P.a z f)) = 0 ∧
    (finrank S (ker (longTest c P.a z f)):ℤ) =
      pair (residual D P) slow - slowNeed D P z

theorem ranks (a : SlowData D P Z) (q : Both D P.a (P.b.toNat-1) Z) :
    RankPair K S D P Z := by
  intro c f
  have t := a.contact.right
  obtain ⟨k,j⟩ := q.formal_ranks a.tests (by omega) c f
  refine ⟨k,j.trans ?_⟩
  obtain ⟨z,r,s⟩ := a.counts
  change (↑(P.b.toNat-1:ℕ):ℤ)+1-P.a-(-pair D slow) -
    loss P.a (-pair D slow) (P.b.toNat-1+1) Z = _
  rw [z,r,s]

variable {ι : Type*} {l : Filter ι} {q : ι → Coble.Div} {m : ι → ℝ}
    {u : ℝ} {n : ι → ℤ}

theorem formal_five_one {p : ι → Powers} {z : ι → ℚ}
    (h : Along l q m r (fun _ => 1))
    (b : Tendsto (fun i => (p i).b / m i) l (𝓝 β)) :
    ∀ᶠ i in l, SlowData (q i) (p i) (z i) → RankPair K S (q i) (p i) (z i) := by
  filter_upwards [slow_determinants (z:=z) h b] with i g
  exact fun a => ranks a (g a)

end
end EPI.Elliptic
