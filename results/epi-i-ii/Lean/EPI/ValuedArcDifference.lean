import EPI.ValuedArcLink

/-! Specialize a divided difference, without dividing by a uniformizer. The scale may have arbitrary positive valuation in the geometric generic field. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}

structure Secant (π : Place A K L) (u v : Fin n → K) (U W : Fin n → L) (c : L) : Prop where
  base : At π u U
  tip : At π u W
  slope : At π v (fun i => (W i - U i)/c)
  nonzero : v ≠ 0
  step : c ≠ 0
  small : Related π 0 c

theorem secant (l : Normalizes π) (x : At π u U) (y : At π u W) (d : U ≠ W) :
    ∃ v c, Secant π u v U W c := by
  have h : W - U ≠ 0 := sub_ne_zero.mpr d.symm
  obtain ⟨a,v,b,t,r⟩ := l _ h
  have s : At π v (fun i => (W i - U i)/a⁻¹) := by
    intro i
    dsimp only
    rw [div_inv_eq_mul,mul_comm]
    exact r i
  refine ⟨v,a⁻¹,x,y,s,t,inv_ne_zero b,?_⟩
  obtain ⟨i,k⟩ := Function.ne_iff.mp t
  have m := ((y i).sub (x i)).mul ((r i).inv k)
  have p : a * (W i - U i) ≠ 0 := (r i).ne k
  rw [sub_self,zero_mul,Pi.sub_apply,mul_inv,mul_left_comm,mul_inv_cancel₀
    (right_ne_zero_of_mul p),mul_one] at m
  exact m

theorem Secant.difference (D : Secant π u v U W c) (t : Linked π f g) :
    Related π (Image.diff u f v) ((eval W g - eval U g)/c) := by
  obtain ⟨F,rfl,rfl⟩ := t
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [map_C,map_C,eval_C,eval_C,sub_self,zero_div,
      show Image.diff u (C (π.special a)) v = 0 by simp [Image.diff]]
    exact .zero _
  | add F G h k =>
    rw [map_add,map_add,map_add,map_add,diff_add,add_sub_add_comm,add_div]
    exact h.add k
  | mul_X F i h =>
    rw [map_mul,map_mul,map_X,map_X,diff_mul,diff_x,eval_X,map_mul,map_mul,eval_X,eval_X]
    have e := (((Linked.fixed π F).val D.tip).mul (D.slope i)).add ((D.base i).mul h)
    convert e using 1
    ring

theorem Secant.vanishing (D : Secant π u v U W c) (t : Linked π f g)
    (r : eval W g = eval U g) : Image.diff u f v = 0 :=
  specializes_zero (D.difference t) (by rw [r,sub_self,zero_div])

end
end EPI.Incidence.Coble.ValuedArc
