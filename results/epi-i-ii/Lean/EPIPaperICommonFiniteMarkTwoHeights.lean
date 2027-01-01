import EPIPaperICommonFiniteMarkReversedNodes
import EPIEllipticBinaryUniformScalarTests
import EPIEllipticBinaryMarkedPeriod

/-! The chosen label suffices for both vanishing tests. Once moved, only one height can fail. -/

namespace EPI.Elliptic.FiniteMark
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Mixed Finset
open scoped Classical
variable {D : Coble.Div} {n : ℕ} {σ : Fin 9 → Fin 9}
  {a b c d : Fld} {z : ℝ} {e : ℤ}


section
/-! One period inequality for each of the two heights removes the two signs and all possible lengths of a run. -/
def OpenAt (D : Coble.Div) (σ : Fin 9 → Fin 9) (k : ℤ) :=
  Separated (scalar D k σ ^ 2) (scalar D k (σ ∘ flip) ^ 2)

theorem OpenAt.det {k : ℤ} {h N : ℤ} {l : ℕ → ℤ}
    (p : OpenAt D σ k) (r : Balanced n h l) (i : 2*N = n+h)
    (e : a^2 = scalar D k σ ^ 2) (f : b^2 = traceParam^2) :
    (limiting n N l a b).det ≠ 0 := by
  have j := (reflected_period D k σ).pow 2
  rw [zpow_ofNat,zpow_ofNat,← e] at j
  rw [OpenAt,← e] at p
  apply actual_limiting_det_finite r i
  · intro u
    exact j.ne.1 (by rw [u];simp)
  · intro u
    apply p.1
    refine Reflects.unique ?_ j.rel
    rw [u]
    simpa using Reflects.nat 1
  · intro u
    apply p.1
    refine Reflects.unique ?_ j.rel
    rw [u]
    simpa using (Reflects.nat 0).sub (Reflects.nat 1)
  intro B _ _
  rw [inv_pow,f]
  exact no_trace j p B

def Two (D : Coble.Div) (σ : Fin 9 → Fin 9) (k : ℤ) :=
  OpenAt D σ (k-1) ∧ OpenAt D σ k

theorem Two.det (s : Two D σ (n+1)) (p : Tests e (numbers D).x n z)
    (hA : a^2 = scalar D n σ ^ 2) (hB : b^2 = scalar D (n+1) σ ^ 2)
    (hX : c^2 = traceParam^2) :
    (limiting n (n-(numbers D).x) (lower e (numbers D).x n z) a c).det ≠ 0 ∧
    (limiting (n+1) (n+1-(numbers D).x) (higher e (numbers D).x n z) b c).det ≠ 0 := by
  have h := s.1
  rw [add_sub_cancel_right] at h
  exact ⟨h.det p.squares.small (by omega) hA hX,
    s.2.det p.squares.large (by omega) hB hX⟩
end

section
/-! Both scalar vanishings for arbitrary higher coefficients at the selected original labeling. -/
open EPI.Elliptic.Binary
variable {K : Type*} [Field K]

theorem Two.units (g : Tests e (numbers D).x n z)
    (hn : 0 < n) (c : TateData K D n) (q : Two D c.label (n+1)) :
    IsUnit (small c e z).det ∧ IsUnit (large c e z).det := by
  obtain ⟨A,i,x⟩ := square_lift c.base c.left
  obtain ⟨B,j,y⟩ := square_lift c.base c.right
  obtain ⟨X,k,t⟩ := square_lift c.base c.common
  obtain ⟨u,v⟩ := q.det g i j k
  have p := g.squares
  have l := limiting_extend p.small c.base u
  have r := limiting_extend p.large c.base v
  rw [x,t] at l
  rw [y,t] at r
  exact ⟨full_unit p.small (by omega) hn l,full_unit p.large (by omega) (by omega) r⟩

theorem Two.vanish [CharZero K] (u v : Torus K D)
    (g : Tests e (numbers D).x n z) (p : 0 < n)
    (j : Two D u.label (n+1)) (k : Two D v.label (n+1)) :
    Vanishing u n (lower e (numbers D).x n z) ∧
    Vanishing v (n+1) (higher e (numbers D).x n z) := by
  have s := g.squares
  constructor
  · exact scalar_vanish u s.small p (Two.units g p (u.data n) j).1
  apply scalar_vanish v _ (by omega)
  · simpa only [large,UnitTest,Torus.data,Nat.cast_add_one] using (Two.units g p (v.data n) k).2
  · simpa only [Nat.cast_add_one] using s.large
end

section
/-! After one asymmetry check the conjugate can equal the inverse at at most one height. -/
def square (D : Coble.Div) (σ : Fin 9 → Fin 9) (j : ℤ) := scalar D j σ ^ 2

def Moved (D : Coble.Div) (σ : Fin 9 → Fin 9) :=
  square D σ 0 ≠ square D (σ ∘ flip) 0

theorem step (D : Coble.Div) (σ : Fin 9 → Fin 9) (k : ℤ) :
    square D σ k = square D σ 0 * EPI.Elliptic.w ^ (-4*k) := by
  rw [square,square,scalar_step D k,mul_pow,← zpow_mul,← zpow_natCast (EPI.Elliptic.w ^ (-2*k:ℤ)),← zpow_mul]
  congr 2
  push_cast
  ring

theorem conjugate_product (D : Coble.Div) (σ : Fin 9 → Fin 9) (k : ℤ) :
    square D σ k * square D (σ ∘ flip) k = 1 ↔
      square D σ 0 * square D (σ ∘ flip) 0 = EPI.Elliptic.w ^ (8*k) := by
  rw [step,step D (σ ∘ flip),mul_mul_mul_comm,← zpow_add₀ w_ne,
      show -4*k + -4*k = -(8*k) by ring,zpow_neg,← div_eq_mul_inv,div_eq_iff (zpow_ne_zero _ w_ne),one_mul]

theorem Moved.at_degree (p : Moved D σ) (k : ℤ) :
    square D σ k ≠ square D (σ ∘ flip) k := by
  rw [step,step D (σ ∘ flip)]
  exact fun h => p (mul_right_cancel₀ (zpow_ne_zero _ w_ne) h)

theorem Moved.bad (p : Moved D σ) {k : ℤ} (t : ¬ OpenAt D σ k) :
    square D σ 0 * square D (σ ∘ flip) 0 = EPI.Elliptic.w ^ (8*k) := by
  have h : square D σ k = (square D (σ ∘ flip) k)⁻¹ :=
    Classical.byContradiction fun h => t ⟨p.at_degree k,h⟩
  apply (conjugate_product D σ k).mp
  rw [h]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (reflected_period D k σ).ne.2)

theorem Moved.only (p : Moved D σ) {k l : ℤ} (t : ¬ OpenAt D σ k)
    (u : ¬ OpenAt D σ l) : k = l := by
  have h := (p.bad t).symm.trans (p.bad u)
  by_contra w
  apply Binary.w_order (8*k-8*l) (by omega)
  rw [zpow_sub₀ w_ne,h,div_self (zpow_ne_zero _ w_ne)]

theorem Moved.either (p : Moved D σ) {k l : ℤ} (h : k+1 < l) :
    Two D σ k ∨ Two D σ l := by
  by_contra! q
  have r (i : ℤ) (a : ¬ Two D σ i) : ∃ j, i-1 ≤ j ∧ j ≤ i ∧ ¬ OpenAt D σ j := by
    by_cases b : OpenAt D σ i
    · exact ⟨i-1,le_rfl,by omega,fun y => a ⟨y,b⟩⟩
    exact ⟨i,by omega,le_rfl,b⟩
  obtain ⟨i,_,v,k⟩ := r _ q.1
  obtain ⟨j,u,_,l⟩ := r _ q.2
  have := p.only k l
  omega
end

end
end EPI.Elliptic.FiniteMark
