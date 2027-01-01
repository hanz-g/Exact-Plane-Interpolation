import EPIEllipticLaurentTheta
import EPIPaperIFormalEllipticRanks

/-! I (5.3) for the actual functional equations on the ordered multiplicative square. No matrix or topology assumption. -/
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

open Module LinearMap PowerSeries EPI.Incidence.Coble.SmoothingWithArcs
variable {D : Coble.Div} {A : Powers} {z : ℚ}

def rawTest (D : Coble.Div) (A : Powers) (z : ℚ) (n o : ℕ) (L : (PowerSeries K)ˣ)
    (P : (LaurentSeries K)ˣ) (ξ : PowerSeries K) :=
  rawSpace n (n-2*(numbers D).x) (n-(numbers D).x) (rows A.a z o) L P ξ

def RawPair (K : Type*) [Field K] (D : Coble.Div) (A : Powers) (z : ℚ) :=
  ∀ (a : TateData K D (A.b.toNat-1)) (P : (LaurentSeries K)ˣ),
    finrank (LaurentSeries K) (rawTest D A z (A.b.toNat-1) 1 a.low P a.trace) = 0 ∧
    (finrank (LaurentSeries K) (rawTest D A z A.b.toNat 0 a.high P a.trace):ℤ) =
      pair (residual D A) slow - slowNeed D A z

theorem raw_ranks (a : SlowData D A z) (r : RankPair K (LaurentSeries K) D A z) :
    RawPair K D A z := by
  intro c P
  have b := a.contact.right
  have hn : 0 < A.b.toNat-1 := by omega
  have p := a.profiles
  obtain ⟨e⟩ := raw_equivalence p.small (N:=↑(A.b.toNat-1:ℕ)-(-pair D slow))
    (by omega) hn c.low P c.trace (rows A.a z 1)
  obtain ⟨f⟩ := raw_equivalence p.large (N:=↑(A.b.toNat-1:ℕ)+1-(-pair D slow))
    (by omega) (by omega) c.high P c.trace (rows A.a z 0)
  obtain ⟨u,v⟩ := r c (includePS K)
  refine ⟨e.finrank_eq.trans u,?_⟩
  refine Eq.trans ?_ ((Int.ofNat_inj.mpr f.finrank_eq).trans v)
  rw [rawTest,← Nat.cast_add_one,Nat.sub_add_cancel (by omega : 1 ≤ A.b.toNat)]
  rfl
variable {ι : Type*} {l : Filter ι} {q : ι → Coble.Div} {m : ι → ℝ}
    {u : ℝ} {n : ι → ℤ}

theorem raw_five_one {p : ι → Powers} {z : ι → ℚ}
    (h : Along l q m r (fun _ => 1))
    (b : Tendsto (fun i => (p i).b / m i) l (𝓝 β)) :
    ∀ᶠ i in l, SlowData (q i) (p i) (z i) → RawPair K (q i) (p i) (z i) := by
  filter_upwards [formal_five_one (K:=K) (S:=LaurentSeries K) (z:=z) h b] with i g
  exact fun a => raw_ranks a (g a)

end
end EPI.Elliptic
