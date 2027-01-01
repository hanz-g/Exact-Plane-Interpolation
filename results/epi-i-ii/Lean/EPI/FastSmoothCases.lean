import EPI.FastSmoothResidue

/-! Three tests for the limit of a singular point. A finite multiple root is detected by the vertical polar. At infinity the leading coefficient has to be singular or tangent to the old curve. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {r₁ : Bin K} {r₂ : Bin L} {α : Fin (m+1) → K} {β : Fin (m+1) → L}

def Tangent (u : Fin n → K) (f r : H n K) :=
  ∀ k l, eval u (pderiv k r) * eval u (pderiv l f) =
    eval u (pderiv l r) * eval u (pderiv k f)

def SimpleFinite (B : Bin K) := ∀ a, atPair a 1 B = 0 → atPair a 1 (pderiv 0 B) ≠ 0

structure RegularAt (u : Fin n → K) (f : H n K) (D : Fin (m+1) → H n K) : Prop where
  leading : ¬ Singular u (D 0)
  base : ¬ Singular u f
  transverse : eval u f = 0 → eval u (D 0) = 0 → ¬ Tangent u f (D 0)
  finite : eval u f = 0 → SimpleFinite (fiberAt u D)

theorem DataAt.finite (p : DataAt π u U f g D E) (i : Related π a (eval U g / h))
    (z : h ≠ 0) (r : Related π 0 h) (d : 0 < m) (s : Singular U (stack g h E)) :
    eval u f = 0 ∧ Scaled u f D 0 a 1 := by
  have b : eval U g = h * (eval U g / h) := (mul_div_cancel₀ _ z).symm
  have e := r.mul i
  rw [zero_mul,← b] at e
  refine ⟨(p.base.val p.coord).unique e,p.specialize r i (.one π) (scaled d ?_ b z)⟩
  rwa [mul_one]

theorem DataAt.infinite (p : DataAt π u U f g D E) (i : Related π 0 (h / eval U g))
    (z : eval U g ≠ 0) (d : 0 < m) (s : Singular U (stack g h E)) :
    eval u (D 0) = 0 ∧ Tangent u f (D 0) ∧ (eval u f = 0 ∨ Critical u (D 0)) := by
  have w : Scaled U g E (eval U g) 1 (h / eval U g) := by
    apply scaled d _ (mul_one _).symm z
    rwa [mul_div_cancel₀ _ z]
  have t := p.specialize (p.base.val p.coord) (.one π) i w
  have l := t.root
  rw [fiber_lead] at l
  refine ⟨l,fun k j => ?_,or_iff_not_imp_left.mpr fun y k => ?_⟩
  · have h (r : Fin n) := pair_link (p.coeff_diff r) (.one π) i
    have h' (r : Fin n) := (p.base.partialAt r).val p.coord
    have e := (h k).mul (h' j)
    rw [w.minor z k j] at e
    simpa only [along_lead] using e.unique ((h j).mul (h' k))
  have e := t.gradient k
  rw [along_lead,leading_prime,l,mul_zero,mul_zero,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left y

theorem RegularAt.smooth (b : RegularAt u f D) (p : DataAt π u U f g D E)
    (l : Normalizes π) (z : h ≠ 0) (r : Related π 0 h) (d : 0 < m) :
    ¬ Singular U (stack g h E) := by
  intro s
  rcases ValuedArc.compare l z (eval U g) with ⟨a,i⟩|⟨k,i⟩
  · obtain ⟨e,q⟩ := p.finite i z r d s
    refine b.base ⟨e,fun j => ?_⟩
    have y := q.gradient j
    rw [zero_mul,zero_add] at y
    exact (mul_eq_zero.mp y).resolve_right (b.finite e a q.root)
  obtain ⟨v,t,y⟩ := p.infinite i k d s
  rcases y with j|j
  · exact b.transverse j v t
  exact b.leading ⟨v,j⟩

theorem DataAt.root_cases (p : DataAt π u U f g D E) (l : Normalizes π)
    (z : h ≠ 0) (r : Related π 0 h) (s : eval U (stack g h E) = 0) :
    (eval u f = 0 ∧ ∃ a, Related π a (eval U g / h) ∧ atPair a 1 (fiberAt u D) = 0) ∨
    (eval U g ≠ 0 ∧ Related π 0 (h / eval U g) ∧ eval u (D 0) = 0) := by
  rcases ValuedArc.compare l z (eval U g) with ⟨a,i⟩|⟨k,i⟩
  · have b : eval U g = h * (eval U g / h) := (mul_div_cancel₀ _ z).symm
    have e := r.mul i
    rw [zero_mul,← b] at e
    exact .inl ⟨(p.base.val p.coord).unique e,a,i,
      specializes_zero (pair_link p.binary i (.one π)) (root (by rwa [mul_one]) b z)⟩
  refine .inr ⟨k,i,?_⟩
  rw [← fiber_lead u D]
  exact specializes_zero (pair_link p.binary (.one π) i)
    (root (by rwa [mul_div_cancel₀ _ k]) (mul_one _).symm k)

end
end EPI.Incidence.Coble.FastSmooth
