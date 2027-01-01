import EPI.TailResidual
import EPI.TailSubtraction

/-! Geometric input for the residual system is isolated in Surface. Ray exclusion for an effective sum and the index comparison are deductions. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

open Class

structure Surface (h cost : Class → ℤ) : Prop extends Restrictions h cost where
  decomposition : ∀ D : Class, 0 < h D → ∃ (n : ℕ) (R : Fin n → Class),
    (∀ i, (R i).PrimeGeometry) ∧ D.p = ∑ i, (R i).p ∧ D.k = ∑ i, (R i).k
  vanishing : ∀ D : Class, 0 < D.minusK.sq →
    (∀ R : Class, R.PrimeGeometry → 0 ≤ D.minusK.inner R) →
    h D = 1+(D.sq-D.k)/2

variable {h cost : Class → ℤ} {D : Class} {l S k H : ℤ}

theorem Surface.exclusion (t : Surface h cost) (a : D.p = 0) (b : 0 < D.k) :
    h D ≤ 0 := by
  by_contra! f
  obtain ⟨n,R,w,g,i⟩ := t.decomposition D f
  have s := (sum_eq_zero_iff_of_nonneg (s:=univ)
      (f:=fun j => (R j).p) (fun j _ => (w j).prime.left)).mp (g.symm.trans a)
  have u : D.k ≤ 0 := by
    rw [i]
    refine sum_nonpos fun j y => ?_
    obtain ⟨r,x,_,e⟩ := (w j).toFuture.first_ray (s j y)
    exact (w j).cusp r x e
  omega

theorem Surface.adjoint (t : Surface h cost) (g : D.Frame l S k) (u : 0 < l)
    (w : 0 < S) (a : Adjoint l S (k+1)) : h D = index l S k := by
  obtain ⟨x,y⟩ := g.nef_big u w a
  exact (t.vanishing D x y).trans g.euler

theorem Surface.elementary (t : Surface h cost) (g : D.Frame l S k)
    (e : Elementary l S k H) : h D ≤ H := by
  have ⟨u,v,w⟩ := g.coords
  obtain ⟨a,b⟩ := e
  rcases b with j|j|⟨r,f⟩|⟨i,j,x,y⟩
  · exact (t.negative D (Or.inl (by omega))).trans a
  · exact (t.negative D (Or.inr (by omega))).trans a
  · subst S
    rcases f with z|z
    · exact (t.exclusion (by omega) (by omega)).trans a
    rcases lt_or_ge l 0 with y|y
    · exact (t.negative D (Or.inr (by omega))).trans a
    have := t.zero_bound g y
    omega
  · rw [t.adjoint g j i x]
    exact y

theorem Surface.bound (t : Surface h cost) (g : D.Frame l S k)
    (e : Residual l S k H) : h D ≤ H := by
  rcases e with u|⟨a,r,b⟩|⟨a,i,b⟩
  · exact t.elementary g u
  · subst S
    exact (t.zero_bound g a).trans b
  · exact (t.positive_bound g a i).trans b

end
end EPI.Tail
