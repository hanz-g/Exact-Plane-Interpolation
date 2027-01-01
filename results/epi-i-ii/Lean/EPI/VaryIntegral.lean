import EPI.VaryProfile

/-! Clear a common nonzero specialized factor in the specialization relation. This also proves the integrality of a trace recovered from the normalized restriction. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}

variable {a b : Rat K} {a' b' : Rat L}


theorem axis_not_unit (K : Type*) [Field K] : ¬IsUnit (axis K) := by
  intro h
  simpa [axis] using h.map (eval ![(0:K),1])

theorem RatRel.clear (h : RatRel π (inc (f*p)) (inc (f'*p')))
    (l : Coeff π f f') (t : f ≠ 0) : Coeff π p p' := by
  obtain ⟨a,b,c,d,u,v,r,y,z⟩ := h
  have nb : b ≠ 0 := by
    intro k
    subst b
    exact axis_not_unit K (r (dvd_refl _) (dvd_zero _))
  have w := (polynomialLink π).mul v l
  rw [← map_mul,← mul_assoc] at y z
  obtain ⟨q,e,g⟩ := quotient_coeff w (mul_ne_zero nb t) u (inc_inj z.symm)
  have eq := mul_left_cancel₀ (mul_ne_zero nb t) ((inc_inj y).trans e)
  exact eq.symm ▸ g

theorem RatRel.extract (h : RatRel π (inc p) (inc p')) : Coeff π p p' :=
  RatRel.clear (f:=1) (f':=1) (by simpa using h) (polynomialLink π).one one_ne_zero

theorem trace_coeff (t : ChartPair π x x') (o : Marked.Open x) (z : Coeff π f f')
    (l : Planar x n f p) (h : Planar x' n f' p') : Coeff π p p' := by
  obtain ⟨_,F,a,rfl,r⟩ := l
  obtain ⟨_,G,b,rfl,s⟩ := h
  have k := ((include_rel (t.coord 0)).pow (6*n+1)).mul (t.restrict o z)
  rw [affine_formula _ a,affine_formula _ b] at k
  have m := (polynomialLink π).mul t.nodes k.extract
  rw [r,s] at m
  have rel : Coeff π (axis K * (finite x ^ 2)^n) (axis L * (finite x' ^ 2)^n) :=
    (polynomialLink π).mul (axis_rel π) ((polynomialLink π).pow ((polynomialLink π).pow t.nodes 2) n)
  apply RatRel.clear _ rel (mul_ne_zero (axis_nonzero _) (pow_ne_zero _ (pow_ne_zero _ (finite_ne _))))
  exact include_rel m

end
end EPI.Incidence.Coble.Deform
