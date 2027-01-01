import EPI.QuartetClassify
import EPI.QuartetSymmetric

/-! II, Lemma 7.1. Use the original four orders as input. Label the two
first chosen edges ab and ac. Either choice of the third edge works
when the two sums agree. The formula only needs nonnegative residual
degree, so it also includes the short pencils. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module EPI.Leading
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K}

namespace Diagram
theorem residual_table (v : Diagram) :
    let m := v.core.h / 2
    (v.core.even = true → v.core.h = 2*m ∧ v.core.first = m ∧ v.core.last = m) ∧
    (v.core.even = false → v.core.star = true →
      v.core.h = 2*m+1 ∧ v.core.first = m+1 ∧ v.core.last = m) ∧
    (v.core.even = false → v.core.star = false →
      v.core.h = 2*m ∧ v.core.first = m ∧ v.core.last = m-1) := by
  rcases v with ⟨u,_,_,_⟩
  cases u <;> simp [Core.h,Core.b,Core.first,Core.last,Core.even,Core.star]
  omega

theorem limit_ideal (e : General a b c d) (x y z t : ℕ) (s : Bool)
    (h₁ : z+t ≤ x+y) (h₂ : y+t ≤ x+z)
    (h₃ : if s then y+z ≤ x+t else x+t ≤ y+z) :
    let l := (x+y+z+t+1)/2
    let p := x+y-l
    let q := x+z-l
    let r := (if s then x+t else y+z)-l
    let h := l-(p+q+r)
    let m := h/2
    p+q+r ≤ l →
    ∃ v : Diagram, Realizes v x y z t l p q r s ∧ v.core.h = h ∧
      (v.core.even = true ↔ (x+y+z+t)%2 = 0) ∧
      finrank K (W a b c d) = 2 ∧
      (∀ k < l, symbol (weights x y z t) (sites a b c d) k = ⊥) ∧
      (∀ j : ℕ, 1 ≤ j →
        symbol (weights x y z t) (sites a b c d) (l+j) =
          multiple (v.G a b c d j) (forms K (l+j-v.fixedDegree j))) ∧
      ((x+y+z+t)%2 = 0 →
        symbol (weights x y z t) (sites a b c d) l = multiple (v.G a b c d 0) (W a b c d ^ m)) ∧
      ((x+y+z+t)%2 = 1 →
        symbol (weights x y z t) (sites a b c d) l = multiple (v.G a b c d 0) (forms K h)) ∧
      (∀ g : R K, v.residual a b c d 0 g ↔ Marks a b c d
        (if (x+y+z+t)%2 = 1 ∧ s then m+1 else m) m m
        (if (x+y+z+t)%2 = 1 ∧ s = false then m-1 else m) g) := by
  intro l p q r h m hr
  have hv : ∃ v : Diagram, Realizes v x y z t l p q r s := by
    cases s
    · exact of_triangle x y z t l p q r rfl (by dsimp [p,l]; omega)
        (by dsimp [q,l]; omega) (by simp only [Bool.false_eq_true, ↓reduceIte] at h₃
                                    dsimp [r,l]; omega)
    · exact of_star x y z t l p q r rfl (by dsimp [p,l]; omega)
        (by dsimp [q,l]; omega) (by simp only [↓reduceIte] at h₃
                                    dsimp [r,l]; omega) hr
  obtain ⟨v,hh⟩ := hv
  have ⟨hx,hy,hz,ht,hl,hp,hq,hr',hs⟩ := hh
  have hdeg : v.core.h = h := by
    rw [show h = l-(p+q+r) from rfl, ←hl, ←hp, ←hq, ←hr', Diagram.l]; omega
  have he : v.core.even = true ↔ (x+y+z+t)%2 = 0 := by
    have u := v.parity
    rw [hx,hy,hz,ht,hl] at u
    cases ha : v.core.even <;> simp [ha] at u ⊢ <;> omega
  have hw : v.w = weights x y z t := by rw [w,hx,hy,hz,ht]
  refine ⟨v,hh,hdeg,he,W_rank e,?_,?_,?_,?_,?_⟩
  · intro k hk
    rw [←hw]
    exact v.lower_symbol e (hl.symm ▸ hk)
  · intro j hj
    rw [←hw, ←hl]
    exact v.higher_symbol e hj
  · intro h0
    rw [←hw, ←hl, show m = v.core.h / 2 by rw [hdeg]]
    exact v.symbol_even e (he.mpr h0)
  · intro h1
    rw [←hw, ←hl, ←hdeg]
    exact v.odd_symbol e (by cases u : v.core.even <;> first | rfl | have := he.mp u; omega)
  · intro g
    rw [v.residual_zero,show m = v.core.h / 2 by rw [hdeg],Core.half]
    have eq1 : (x+y+z+t)%2 = 1 ↔ v.core.even = false := by
      rw [← Bool.not_eq_true,he]
      omega
    simp only [eq1,←hs]
    rcases v with ⟨u,_,_,_⟩
    cases u <;> simp [Core.first,Core.last,Core.star,Core.even,Core.b]

end Diagram
end
end EPI.Quartet
