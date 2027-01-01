import EPIPaperITorusJetRanks

/-! The original real-speed test, with no restriction on denominators or proximity to a preferred speed. -/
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

def Torus.realSpace (s : Torus K D) (a : ℤ) (z : ℝ) (n o : ℕ) :=
  rawSpace n (n-2*(numbers D).x) (n-(numbers D).x) (rows a z o) (s.factor n) s.root s.trace

theorem Both.real_ranks (q : Both D a n z) (g : Tests a (numbers D).x n z)
    (hn : 0 < n) (s : Torus K D) :
    finrank (LaurentSeries K) (s.realSpace a z n 1) = 0 ∧
    (finrank (LaurentSeries K) (s.realSpace a z (n+1) 0):ℤ) =
      (n+1:ℤ)-a-(numbers D).x-loss a (numbers D).x (n+1) z := by
  have p := g.squares
  let c := s.data n
  obtain ⟨e⟩ := raw_equivalence p.small (N:=(n:ℤ)-(numbers D).x)
    (by omega) hn c.low s.root c.trace (rows a z 1)
  obtain ⟨f⟩ := raw_equivalence p.large (N:=(n:ℤ)+1-(numbers D).x)
    (by omega) (by omega) c.high s.root c.trace (rows a z 0)
  obtain ⟨u,v⟩ := q.formal_ranks g hn c (includePS K)
  refine ⟨e.finrank_eq.trans u,?_⟩
  refine Eq.trans ?_ ((Int.ofNat_inj.mpr f.finrank_eq).trans v)
  rw [Torus.realSpace,Nat.cast_add_one]
  rfl

end
end EPI.Elliptic
