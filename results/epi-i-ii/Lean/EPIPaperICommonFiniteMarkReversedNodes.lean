import EPIEllipticOneMultiplier
import EPIEllipticFiniteNonresonanceDeterminant
import EPI.CobleInjection

/-! Use the existing quadratic lifts to reflect actual periods and compare the two signs of the trace. -/

namespace EPI.Elliptic.FiniteMark
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Mixed Finset
open scoped Classical
variable {D : Coble.Div} {n : ℕ} {σ : Fin 9 → Fin 9}
  {a b c d : Fld} {z : ℝ} {e : ℤ}


section
/-! Read conjugation on the integral model. No extension of the local involution to an algebraic closure is needed. -/
abbrev second := realize.comp (starRingEnd O)

def Reflects (a b : Fld) := ∃ x : O, realize x = loc a ∧ second x = loc b

def UnitPair (a b : Fld) := ∃ x : Oˣ, realize x = loc a ∧ second x = loc b

theorem Reflects.unique (h : Reflects a b) (k : Reflects a c) : b = c := by
  obtain ⟨x,p,q⟩ := h
  obtain ⟨y,r,s⟩ := k
  have t := realize_injective (p.trans r.symm)
  subst y
  exact loc.injective (q.symm.trans s)

theorem Reflects.add (h : Reflects a b) (k : Reflects c d) : Reflects (a+c) (b+d) := by
  obtain ⟨x,p,q⟩ := h
  obtain ⟨y,r,s⟩ := k
  exact ⟨x+y,by rw [map_add,p,r,map_add],by rw [map_add,q,s,map_add]⟩

theorem Reflects.sub (h : Reflects a b) (k : Reflects c d) : Reflects (a-c) (b-d) := by
  obtain ⟨x,p,q⟩ := h
  obtain ⟨y,r,s⟩ := k
  exact ⟨x-y,by rw [map_sub,p,r,map_sub],by rw [map_sub,q,s,map_sub]⟩

theorem Reflects.mul (h : Reflects a b) (k : Reflects c d) : Reflects (a*c) (b*d) := by
  obtain ⟨x,p,q⟩ := h
  obtain ⟨y,r,s⟩ := k
  exact ⟨x*y,by rw [map_mul,p,r,map_mul],by rw [map_mul,q,s,map_mul]⟩

theorem Reflects.nat (i : ℕ) : Reflects i i := ⟨i,by simp,by simp⟩

theorem UnitPair.rel (h : UnitPair a b) : Reflects a b := by
  obtain ⟨x,p,q⟩ := h
  exact ⟨x,p,q⟩

theorem UnitPair.mul (h : UnitPair a b) (k : UnitPair c d) : UnitPair (a*c) (b*d) := by
  obtain ⟨x,p,q⟩ := h
  obtain ⟨y,r,s⟩ := k
  exact ⟨x*y,by rw [Units.val_mul,map_mul,p,r,map_mul],by rw [Units.val_mul,map_mul,q,s,map_mul]⟩

theorem eval_pow (f : O →+* A) (x : Oˣ) (m : ℤ) : f ↑(x^m) = f x ^ m := by
  let u := Units.map f.toMonoidHom
  change (u (x^m)).val = (u x).val ^ m
  rw [map_zpow,Units.val_zpow_eq_zpow_val]

theorem UnitPair.pow (h : UnitPair a b) (m : ℤ) : UnitPair (a^m) (b^m) := by
  obtain ⟨x,p,q⟩ := h
  exact ⟨x^m,by rw [eval_pow,p,map_zpow₀],by rw [eval_pow,q,map_zpow₀]⟩

theorem UnitPair.inv (h : UnitPair a b) : UnitPair a⁻¹ b⁻¹ := by
  simpa only [zpow_neg_one] using h.pow (-1)

theorem UnitPair.prod {ι : Type*} {g h : ι → Fld} (r : ∀ i, UnitPair (g i) (h i))
    (s : Finset ι) : UnitPair (∏ i ∈ s, g i) (∏ i ∈ s, h i) := by
  induction s using Finset.induction with
  | empty => rw [prod_empty,prod_empty]; exact ⟨1,by simp,by simp⟩
  | @insert a s t ih => rw [prod_insert t,prod_insert t]; exact (r a).mul ih
end

section
/-! The existing quadratic lift exchanges the two short nodes, reverses the long loop, and fixes the trace. -/
open Matrix

def flip : Fin 9 → Fin 9 := ![3,2,1,0,5,4,7,6,8]

theorem twice (i : Fin 9) : flip (flip i) = i := by fin_cases i <;> rfl

def reversal : Equiv.Perm (Fin 9) := Function.Involutive.toPerm flip twice

theorem entry_pair (i : Incidence.Index) : UnitPair (modelPoint i) (modelPoint (frob i)) := by
  have p : ∀ i, start i ≠ 0 := by decide +kernel
  have q : IsUnit (solution i) := is_unit (by rw [show red (solution i) = _ from congrFun residue i]; exact p i)
  refine ⟨q.unit,rfl,?_⟩
  change realize (starRingEnd O (solution i)) = realize (solution (frob i))
  have a := congrFun stable (frob i)
  simp only [Function.comp_apply,frob_twice] at a
  rw [a]

theorem nat_pair (n : ℕ) (v : (n:ZMod 13) ≠ 0) : UnitPair n n := by
  have h : IsUnit (n:O) := is_unit (by
    rw [map_natCast]
    intro e
    apply v
    simpa only [QuadraticAlgebra.re_natCast,QuadraticAlgebra.re_zero] using
      congrArg QuadraticAlgebra.re e)
  exact ⟨h.unit,by change realize (n:O) = _;rw [map_natCast,map_natCast],
    by change second (n:O) = _;rw [map_natCast,map_natCast]⟩

theorem w_pair : UnitPair EPI.Elliptic.w EPI.Elliptic.w := by
  have p : UnitPair (8:Fld) 8 := by simpa using nat_pair 8 (by decide)
  rw [EPI.Elliptic.w,periodOf,div_eq_mul_inv]
  exact (entry_pair 0).mul p.inv

theorem trace_pair : Reflects traceParam traceParam := by
  have h := w_pair.inv.rel
  rw [traceParam,sq,sq]
  exact (w_pair.rel.mul w_pair.rel).add (h.mul h)

theorem node_pair (i : Fin 9) : UnitPair (nodeWeight i) (nodeWeight (flip i)) := by
  have p : UnitPair (2:Fld) 2 := by simpa using nat_pair 2 (by decide)
  rw [nodeWeight,nodeWeight,div_eq_mul_inv,div_eq_mul_inv]
  apply p.mul
  apply UnitPair.inv
  have k := (entry_pair (Fin.natAdd 11 (node i).1)).mul (entry_pair (Fin.natAdd 11 (node i).2))
  fin_cases i <;> try exact k
  conv => arg 2; rw [mul_comm]
  exact k
end

section
/-! The conjugate period, its inverse and the numerical obstruction for both signs. -/
theorem reflected_period (D : Coble.Div) (i : ℤ) (σ : Fin 9 → Fin 9) :
    UnitPair (scalar D i σ) (scalar D i (σ ∘ flip)) := by
  unfold scalar
  apply (w_pair.pow _).mul
  have k (j : Fin 9) := (node_pair j).pow ((adjusted D).2 (σ j).succ)
  convert UnitPair.prod k univ using 1
  have l := Equiv.prod_comp reversal
    (fun j => nodeWeight j ^ (adjusted D).2 (σ (flip j)).succ)
  have h (j : Fin 9) : reversal j = flip j := rfl
  simpa only [Function.comp_apply,h,twice] using l.symm

theorem collapse {F : Type*} [Field F] {x y : F} (u : x ≠ 0) (v : y ≠ 0)
    (h : x+x⁻¹ = y+y⁻¹) : x=y ∨ x=y⁻¹ := by
  have k : (x-y)*(x-y⁻¹)=0 := by
    calc
      _ = x^2-(y+y⁻¹)*x+y*y⁻¹ := by ring
      _ = 0 := by rw [← h,add_mul,inv_mul_cancel₀ u,mul_inv_cancel₀ v];ring
  exact (mul_eq_zero.mp k).imp sub_eq_zero.mp sub_eq_zero.mp

theorem UnitPair.ne (h : UnitPair a b) : a ≠ 0 ∧ b ≠ 0 := by
  obtain ⟨x,f,g⟩ := h
  exact ⟨fun k => (x.isUnit.map realize).ne_zero (by rw [f,k,map_zero]),
    fun k => (x.isUnit.map second).ne_zero (by rw [g,k,map_zero])⟩

def Separated (x y : Fld) := x ≠ y ∧ x ≠ y⁻¹

theorem no_trace (j : UnitPair a b) (p : Separated a b) (B : ℕ) :
    ¬(2+(a+a⁻¹) = (B:Fld)*traceParam^2 ∨ 2-(a+a⁻¹) = (B:Fld)*traceParam^2) := by
  have r := j.rel.add j.inv.rel
  have k : Reflects (2:Fld) 2 := by simpa using Reflects.nat 2
  have y := (Reflects.nat B).mul (trace_pair.mul trace_pair)
  rw [← sq] at y
  intro h
  suffices a+a⁻¹ = b+b⁻¹ from (collapse j.ne.1 j.ne.2 this).elim p.1 p.2
  rcases h with h|h
  · rw [← h] at y
    exact add_left_cancel (y.unique (k.add r))
  rw [← h] at y
  exact sub_right_inj.mp (y.unique (k.sub r))
end

end
end EPI.Elliptic.FiniteMark
