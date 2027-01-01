import EPI.VaryChart

/-! The normalized restriction and all translated rows specialize before passage to the truncated jets. -/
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


theorem ChartPair.restrict (t : ChartPair π x x') (o : Marked.Open x) (l : Coeff π f f') :
    RatRel π (atNode x f) (atNode x' f') := by
  obtain ⟨F,rfl,rfl⟩ := poly_to l
  clear l
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [map_C,map_C,atNode_C,atNode_C]
    exact include_rel (Coeff.constant (show Related π (π.special c) (π.generic c) from ⟨c,rfl,rfl⟩))
  | add a b u v =>
    rw [map_add,map_add,map_add,map_add]
    exact u.add v
  | mul_X a i u =>
    simp only [map_mul,map_X,atNode_X]
    exact u.mul (div_rel (t.coord _) (t.coord _) (rel_chart o) (chart_ne _))

theorem ChartPair.scale (t : ChartPair π x x') (o : Marked.Open x) :
    RatRel π (ratio x) (ratio x') := by
  have h := div_rel ((polynomialLink π).pow t.nodes 2)
    ((polynomialLink π).pow (t.coord 0) 6) (rel_chart o).pow_right (pow_ne_zero _ (chart_ne x))
  simp only [map_pow] at h
  exact h

theorem ChartPair.factor (t : ChartPair π x x') (o : Marked.Open x)
    (c : IsRelPrime (axis K) (finite x)) :
    RatRel π (common x) (common x') := by
  have h := div_rel (axis_rel π) ((polynomialLink π).mul (t.coord 0) t.nodes)
    ((rel_chart o).mul_right c) (mul_ne_zero (chart_ne x) (finite_ne x))
  rw [map_mul,map_mul] at h
  exact h

theorem ChartPair.rows (t : ChartPair π x x') (o : Marked.Open x)
    (c : IsRelPrime (axis K) (finite x)) (l : Coeff π f f')
    {r : Fin (m+1) → R K} {r' : Fin (m+1) → R L} (h : ∀ i, Coeff π (r i) (r' i)) (i) :
    RatRel π (profile x f r i) (profile x' f' r' i) :=
  translated_rel (t.restrict o l) (fun j =>
    ((t.factor o c).mul (include_rel (h j))).mul ((t.scale o).pow _)) i

theorem descend_rows (e : FieldOfDefinition →+* K) (t : ChartPair π (point e) x')
    (l : Coeff π f f') {r w : Levels → R K} {r' w' : Levels → R L}
    (h : ∀ i, Coeff π (r i) (r' i)) (v : ∀ i, Coeff π (w i) (w' i))
    (b : ∀ i, Along (1+2*i.val) (profile x' f' r' i - atNode x' (w' i))) :
    ∀ i, Along (1+2*i.val) (profile (point e) f r i - atNode (point e) (w i)) := by
  intro i
  exact ((t.rows (opens e) (rel_nodes e) l h i).sub (t.restrict (opens e) (v i))).along (b i)

end
end EPI.Incidence.Coble.Deform
