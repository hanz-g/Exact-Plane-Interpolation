import EPI.NormalPrescribe

/-! A first variation of the slow sextic has a unique possible failure of the double point tests, namely its linear term at the first node. Multiplication recovers precisely the third jet for the decic. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

variable {i : Fin 9} {j : Ten} {b : Branch} {Q U : H 2 K}

variable {P : K × K} {U W : Fin 2 → K}

variable {u : LocalData K}

open EPI.Leading
variable {w : Motion K} {j₀ g r : R K}

def derivative (f g : R K) (w : Motion K) : LocalData K := fun i => g + direction (w i) f

def slowCorrection (v : Ten → K × K) (f g : R K) (w : Motion K) :=
  g ∈ ambient K 6 ∧ ∀ i, derivative f g w i ∈ markedIdeal (v i) ^ ordersOf slow i

def gradient (v : Ten → K × K) (u : LocalData K) := top 1 (shift (v 0) (u 0))

theorem lower_zero (l : f ∈ markedIdeal P ^ n) (t : m < n) :
    top m (shift P f) = 0 := by
  ext i
  rw [top,coeff_homogeneousComponent]
  split
  · rw [low l _ (by omega),AddMonoidAlgebra.coeff_zero];rfl
  rw [AddMonoidAlgebra.coeff_zero];rfl

theorem derivative_ne (b : ¬sexticLift v f w) (c : slowCorrection v f g w) :
    gradient v (derivative f g w) ≠ 0 := by
  intro k
  apply b
  refine ⟨g,by have t := c.1;rwa [mem_restrictTotalDegree] at t,fun i => ?_⟩
  by_cases t : i = 0
  · subst i
    by_contra q
    have a : ExactOrder (v 0) (derivative f g w 0) 1 := ⟨c.2 0,q⟩
    exact a.initial k
  change derivative f g w i ∈ _
  simpa [ordersOf,slow,systemClass,t] using c.2 i

theorem product_tip (b : f ∈ sections v Cusp.quartic)
    (a : ∀ i, u i ∈ markedIdeal (v i) ^ ordersOf slow i)
    (k : Fill v decic (scale f u)) :
    ∃ r ∈ sections v relaxedTen, top 3 (shift (v 0) r) =
      gradient v u * top 2 (shift (v 0) f) := by
  obtain ⟨P,m,h⟩ := k
  refine ⟨P,mem_sections.mpr ⟨?_,fun i => ?_⟩,?_⟩
  · rw [mem_restrictTotalDegree] at m
    exact m
  · have y : ordersOf relaxedTen i = ordersOf Cusp.quartic i + ordersOf slow i := by
      by_cases d : i = 0 <;> simp [ordersOf,relaxedTen,slow,Cusp.quartic,systemClass,d]
    have l : ordersOf relaxedTen i ≤ ordersOf decic i := by
      by_cases d : i = 0 <;> simp [ordersOf,relaxedTen,decic,systemClass,d]
    have q : scale f u i ∈ markedIdeal (v i) ^ ordersOf relaxedTen i := by
      rw [y,pow_add]
      exact Ideal.mul_mem_mul ((mem_sections.mp b).2 i) (a i)
    exact (sub_add_cancel P (scale f u i)) ▸
      Ideal.add_mem _ (Ideal.pow_le_pow_right l (h i)) q
  · have z := lower_zero (show P - f * u 0 ∈ markedIdeal (v 0) ^ 4 from h 0)
      (show 3 < 4 by decide)
    rw [map_sub,map_sub,sub_eq_zero,mul_comm f] at z
    have p := initial_mul (show u 0 ∈ markedIdeal (v 0) ^ 1 from a 0)
      (first_order (d:=4) (m:=2) (n:=1) b)
    rw [show 1+2 = (3:ℕ) by rfl] at p
    exact z.trans p

end
end EPI.Incidence.Coble.Normal
