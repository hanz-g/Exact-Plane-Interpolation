import EPI.VaryDivision

/-! Specialization on a chart with denominator prime to the two axes in the closed fiber. -/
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


def RatRel (π : Place S K L) (a : Rat K) (a' : Rat L) : Prop :=
  ∃ p q : R K, ∃ p' q' : R L, Coeff π p p' ∧ Coeff π q q' ∧ IsRelPrime (axis K) q ∧
    inc q * a = inc p ∧ inc q' * a' = inc p'

theorem include_rel (l : Coeff π f f') : RatRel π (inc f) (inc f') :=
  ⟨f,1,f',1,l,(polynomialLink π).one,isRelPrime_one_right,
    by rw [map_one,one_mul],by rw [map_one,one_mul]⟩

theorem div_rel (l : Coeff π p p') (t : Coeff π q q') (h : IsRelPrime (axis K) q)
    (u : q ≠ 0) : RatRel π (inc p / inc q) (inc p' / inc q') :=
  ⟨p,q,p',q',l,t,h,mul_div_cancel₀ _ (inc_ne u),mul_div_cancel₀ _ (inc_ne (t.ne u))⟩

theorem RatRel.zero (π : Place S K L) : RatRel π 0 0 := by
  simpa only [map_zero] using include_rel (π:=π) (f:=0) (f':=0) (polynomialLink π).zero

theorem RatRel.one (π : Place S K L) : RatRel π 1 1 := by
  simpa only [map_one] using include_rel (π:=π) (f:=1) (f':=1) (polynomialLink π).one

theorem RatRel.add (l : RatRel π a a') (h : RatRel π b b') : RatRel π (a+b) (a'+b') := by
  obtain ⟨p,q,P,Q,w,k,t,r,s⟩ := l
  obtain ⟨u,v,U,V,z,g,i,j,n⟩ := h
  let D := polynomialLink π
  refine ⟨v*p+q*u,q*v,V*P+Q*U,Q*V,D.add (D.mul g w) (D.mul k z),D.mul k g,t.mul_right i,?_,?_⟩
  · rw [map_mul,mul_add,mul_comm (inc q),mul_assoc,r,mul_comm (inc v) (inc q),
      mul_assoc (inc q),j,map_add,map_mul,map_mul]
  rw [map_mul,mul_add,mul_comm (inc Q),mul_assoc,s,mul_comm (inc V) (inc Q),
    mul_assoc (inc Q),n,map_add,map_mul,map_mul]

theorem RatRel.neg (l : RatRel π a a') : RatRel π (-a) (-a') := by
  obtain ⟨p,q,P,Q,w,k,t,r,s⟩ := l
  have b : Coeff π (-p) (-P) := by
    rw [← zero_sub,← zero_sub]
    exact (polynomialLink π).sub (polynomialLink π).zero w
  exact ⟨-p,q,-P,Q,b,k,t,by rw [mul_neg,r,map_neg],by rw [mul_neg,s,map_neg]⟩

theorem RatRel.sub (l : RatRel π a a') (h : RatRel π b b') : RatRel π (a-b) (a'-b') := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact l.add h.neg

theorem RatRel.mul (l : RatRel π a a') (h : RatRel π b b') : RatRel π (a*b) (a'*b') := by
  obtain ⟨p,q,P,Q,w,k,t,r,s⟩ := l
  obtain ⟨u,v,U,V,z,g,i,j,n⟩ := h
  let D := polynomialLink π
  exact ⟨p*u,q*v,P*U,Q*V,D.mul w z,D.mul k g,t.mul_right i,
    by rw [map_mul,mul_mul_mul_comm,r,j,map_mul],
    by rw [map_mul,mul_mul_mul_comm,s,n,map_mul]⟩

theorem RatRel.pow (l : RatRel π a a') (n : ℕ) : RatRel π (a^n) (a'^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .one _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul l

end
end EPI.Incidence.Coble.Deform
