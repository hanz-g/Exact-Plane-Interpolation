import EPI.CobleNullPrime

/-! Point evaluations for the complete plane system on the blow-up. At infinity we use the degree bound and on an exceptional curve we use the prescribed order, including the possibility that the value vanishes identically. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

open EPI.Leading

inductive Spot (v : Ten → K × K) where
  | ordinary (x : Fin 2 → K) (outside : ∀ i, x ≠ markCoordinate (v i))
  | infinity (x : Fin 2 → K) (nz : ∃ i, x i ≠ 0)
  | above (j : Ten) (x : Fin 2 → K) (nz : ∃ i, x i ≠ 0)

def value (P : Spot v) (a : Div) (f : R K) : K :=
  match P with
  | .ordinary x _ => eval x f
  | .infinity x _ => eval x (top a.1.toNat f)
  | .above i x _ => eval x (top (ordersOf a i) (shift (v i) f))

def Nonnegative (a : Div) := 0 ≤ a.1 ∧ ∀ i, 0 ≤ a.2 i

theorem Actual.nonnegative (t : Actual v a f) : Nonnegative a :=
  ⟨t.effective.1,t.positive⟩

theorem Nonnegative.add (u : Nonnegative a) (t : Nonnegative b) : Nonnegative (a+b) :=
  ⟨add_nonneg u.1 t.1,fun i => add_nonneg (u.2 i) (t.2 i)⟩

theorem Nonnegative.orders (u : Nonnegative a) (t : Nonnegative b) (i : Ten) :
    ordersOf (a+b) i = ordersOf a i + ordersOf b i := by
  simp only [ordersOf,Prod.snd_add,Pi.add_apply]
  have := u.2 i
  have := t.2 i
  omega

theorem initial_mul {m n : ℕ} {p : K × K} (l : f ∈ markedIdeal p ^ m)
    (e : g ∈ markedIdeal p ^ n) :
    top (m+n) (shift p (f*g)) = top m (shift p f)*top n (shift p g) := by
  have y := (homogeneousComponent_isHomogeneous m (shift p f)).mul
    (homogeneousComponent_isHomogeneous n (shift p g))
  rw [← homogeneousComponent_eq_self y]
  ext d
  rw [coeff_homogeneousComponent,coeff_homogeneousComponent]
  split
  · exact (initial_prod l e _ (by assumption)).symm
  rfl

theorem value_add (P : Spot v) (a : Div) (f g : R K) :
    value P a (f+g) = value P a f + value P a g := by
  cases P <;> simp only [value,map_add]

theorem value_mul (P : Spot v) (u : Nonnegative a) (t : Nonnegative b)
    (l : f ∈ sections v a) (e : g ∈ sections v b) :
    value P (a+b) (f*g) = value P a f * value P b g := by
  obtain ⟨d,m⟩ := mem_sections.mp l
  obtain ⟨y,n⟩ := mem_sections.mp e
  cases P with
  | ordinary => exact map_mul _ _ _
  | infinity x _ =>
    simp only [value,Prod.fst_add,Int.toNat_add u.1 t.1,top_mul d y,map_mul]
  | above i x _ =>
    simp only [value,u.orders t i]
    rw [initial_mul (m i) (n i),map_mul]

end
end EPI.Incidence.Coble
