import EPI.NearMinimum

/-! Effective orders cut out by a single curve. Sum the four scalar
length identities. The same effective orders will enter the nef intersection. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine

variable {w v a b : Orders} {i j n : ℕ}

def take (w v : Orders) (i : ℕ) : Orders :=
  ⟨cap i w.l,cap (v.p-i) w.p,cap (v.q-i) w.q,cap (v.r-i) w.r⟩

def price (w e : Orders) :=
  (w.l+1)*e.l + (w.p+1)*e.p + (w.q+1)*e.q + (w.r+1)*e.r

theorem take_feasible (r : Compatible v) (h : i ≤ v.l) : Feasible (take w v i) v := by
  unfold Compatible at r
  simp only [Feasible,take,cap]
  omega

theorem take_zero (h : near w = 0) : near (take w v i) = 0 := by
  simp only [near,take,cap] at *
  omega

theorem moved_halves {x y z : ℕ} (h : Adjacent x y) (e : i ≤ z) :
    tri x + tri y + cap (z-i) (x+y)^2 =
      tri (x+i-z) + tri (y+i-z) + (x+y+1)*cap (z-i) (x+y) := by
  rw [show x+i-z=x-(z-i) by omega,show y+i-z=y-(z-i) by omega]
  exact halves x y _ h.1 h.2

theorem Split.sum (s : Split w v a b) (r : Compatible v) (h : i ≤ v.l) :
    charges a + charges b + energy (take w v i) =
      cost a v i + cost b v i + price w (take w v i) := by
  have p := s.center
  have t := halves a.l b.l i p.2 (by have := p.1;omega)
  obtain ⟨x,y,z⟩ := r
  have m := moved_halves s.first (h.trans x)
  have n := moved_halves s.second (h.trans y)
  have l := moved_halves s.third (h.trans z)
  rw [← s.merge]
  simp only [combine,charges,energy,take,cost,rest,price]
  omega

end
end EPI.Adjoint.Near
