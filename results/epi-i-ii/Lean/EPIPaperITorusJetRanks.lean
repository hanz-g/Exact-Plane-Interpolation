import EPIEllipticTorusPowers

/-! I (5.3) with a common multiplicative point, fixed degree-zero line and unscaled Taylor jets. -/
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

open EPI.Incidence.Coble.SmoothingWithArcs

def TorusRanks (K : Type*) [Field K] (D : Coble.Div) (A : Powers) (z : ℚ) : Prop :=
  ∀ s : Torus K D,
    finrank (LaurentSeries K) (s.space A z (A.b.toNat-1) 1) = 0 ∧
    (finrank (LaurentSeries K) (s.space A z A.b.toNat 0):ℤ) =
      pair (residual D A) slow - slowNeed D A z

theorem torus_rank (a : SlowData D A z) (r : RawPair K D A z) : TorusRanks K D A z := by
  intro s
  have b := a.contact.right
  have e : (↑(A.b.toNat-1:ℕ):ℤ)+1 = A.b.toNat := by omega
  obtain ⟨x,y⟩ := r (s.data _) s.root
  rw [Torus.space_eq,Torus.space_eq]
  have ee : (s.data (A.b.toNat-1)).high = s.factor A.b.toNat := congrArg s.factor e
  rw [ee] at y
  exact ⟨x,y⟩

variable {ι : Type*} {l : Filter ι} {q : ι → Coble.Div} {m : ι → ℝ}
    {u : ℝ} {n : ι → ℤ}

theorem torus_five_one {p : ι → Powers} {z : ι → ℚ}
    (h : Along l q m r (fun _ => 1))
    (b : Tendsto (fun i => (p i).b / m i) l (𝓝 β)) :
    ∀ᶠ i in l, SlowData (q i) (p i) (z i) → TorusRanks K (q i) (p i) (z i) := by
  filter_upwards [raw_five_one (K:=K) (z:=z) h b] with i g
  exact fun a => torus_rank a (g a)

end
end EPI.Elliptic
