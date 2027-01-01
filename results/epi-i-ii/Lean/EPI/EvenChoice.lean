import EPI.EvenPrescribe

/-! A new quadruple with exactly the original ordered directions. All
fixed factors agree up to nonzero scalars for every degree. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}


open EPI.Leading EPI.Matching EPI.Polar Filter Conic
namespace SplitPencil
variable {p r k x y z t l n : K} {v : Diagram}

structure Choice (o : Cluster K) where
  a : K × K
  b : K × K
  c : K × K
  d : K × K
  general : General a b c d
  aligned : ∃ p x y z, Directions o.v p x y z o.a o.b o.c o.d ∧
    Directions o.v p x y z a b c d

variable {o : Cluster K}
namespace Choice
variable (u : Choice o)

def asCluster : Cluster K := ⟨o.v,u.a,u.b,u.c,u.d,u.general,o.pace⟩

theorem factors (j : ℕ) (V : Submodule K (R K)) :
    multiple (o.v.G u.a u.b u.c u.d j) V =
      multiple (o.v.G o.a o.b o.c o.d j) V := by
  obtain ⟨p,x,y,z,h,g⟩ := u.aligned
  rw [h.fixed,g.fixed,scalar_multiple _ _ (g.weight_ne _),
    scalar_multiple _ _ (h.weight_ne _)]

theorem away (j : ℕ) (hj : j ≠ o.v.l ∨ o.v.core.even = false) :
    u.asCluster.allowed j = o.allowed j := by
  change o.v.target _ _ _ _ _ = o.v.target _ _ _ _ _
  rw [Diagram.target,Diagram.target]
  split
  · rfl
  next h =>
    have z : ¬(j-o.v.l = 0 ∧ o.v.core.even = true) := by
      rintro ⟨a,b⟩
      rcases hj with c|c
      · omega
      · simp [c] at b
    simp only [Diagram.part,Diagram.tailSpace,ite_eq_right z]
    exact u.factors _ _

end Choice

theorem choices [CharZero K] (o : Cluster K) :
    ∀ᶠ p : K in cofinite, ∀ᶠ r : K in cofinite, ∀ᶠ t : K in cofinite,
      ∃ u : Choice o, Squares p r (t^2) u.a u.b u.c u.d := by
  have h : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  filter_upwards [directions o.v o.general] with p a
  obtain ⟨x,y,z,e⟩ := a
  obtain ⟨l,m,n⟩ := e.distinct o.general
  filter_upwards [h] with r hr
  filter_upwards [h,admissible l m n hr] with t ht g
  obtain ⟨a,b,c,d,j,r,w⟩ := prescribe o.v p (pow_ne_zero 2 ht) g
  exact ⟨⟨a,b,c,d,j,_,_,_,_,e,r⟩,w⟩

end SplitPencil

end
end EPI.Quartet
