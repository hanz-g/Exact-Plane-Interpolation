import EPI.NearMedian

/-! Round the middle direction down and the other two up in the first
list. The central and directional totals remain balanced through every raise. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine

variable {w v a b : Orders} {i j n : ℕ}

def Balanced (x y : ℕ) := y ≤ x ∧ x ≤ y+1
def Adjacent (x y : ℕ) := x ≤ y+1 ∧ y ≤ x+1

def slopes (w v : Orders) (k : ℕ) := near (rest w v k)

structure Split (w v a b : Orders) : Prop where
  merge : combine a b = w
  center : Balanced a.l b.l
  first : Adjacent a.p b.p
  second : Adjacent a.q b.q
  third : Adjacent a.r b.r
  every : ∀ k, Balanced (slopes a v k) (slopes b v k)

def hi (n : ℕ) := (n+1)/2
def lo (n : ℕ) := n/2

theorem high_low (w v k : ℕ) :
    hi w+k-v = lo w+k-v + extra w v k := by
  unfold hi lo extra
  omega

theorem split_exists (w v : Orders) : ∃ a b, Split w v a b := by
  have m := median (chain w.p w.q v.p v.q) (chain w.q w.r v.q v.r) (chain w.p w.r v.p v.r)
  rcases m with h|h|h
  · refine ⟨⟨hi w.l,lo w.p,hi w.q,hi w.r⟩,⟨lo w.l,hi w.p,lo w.q,lo w.r⟩,?_,?_,?_,?_,?_,?_⟩
    · cases w; simp only [combine,hi,lo,Orders.mk.injEq];omega
    all_goals try (simp only [Balanced,Adjacent,hi,lo];omega)
    intro k
    have t := signs h (extra_le _ _) (extra_le _ _) k
    simp only [Balanced,slopes,near,rest,high_low]
    omega
  · refine ⟨⟨hi w.l,hi w.p,lo w.q,hi w.r⟩,⟨lo w.l,lo w.p,hi w.q,lo w.r⟩,?_,?_,?_,?_,?_,?_⟩
    · cases w; simp only [combine,hi,lo,Orders.mk.injEq];omega
    all_goals try (simp only [Balanced,Adjacent,hi,lo];omega)
    intro k
    have t := signs h (extra_le _ _) (extra_le _ _) k
    simp only [Balanced,slopes,near,rest,high_low]
    omega
  · refine ⟨⟨hi w.l,hi w.p,hi w.q,lo w.r⟩,⟨lo w.l,lo w.p,lo w.q,hi w.r⟩,?_,?_,?_,?_,?_,?_⟩
    · cases w; simp only [combine,hi,lo,Orders.mk.injEq];omega
    all_goals try (simp only [Balanced,Adjacent,hi,lo];omega)
    intro k
    have t := signs h (extra_le _ _) (extra_le _ _) k
    simp only [Balanced,slopes,near,rest,high_low]
    omega

end
end EPI.Adjoint.Near
