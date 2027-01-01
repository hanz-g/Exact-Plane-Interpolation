import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.Ring

/-! Local pole-order independence for the exact integral Weierstrass coordinates.
The input is the actual local frame ring and its overlap restriction: a²X=b and
a³Y=c, with a vanishing at the marked field point and b,c nonzero. Clearing powers
with Polynomial.scaleRoots and evaluating at that point proves independence of
the even and odd pole families. This is the algebraic step needed for the actual
normal form A(X)+B(X)Y, without native dependent polynomial sums. -/
namespace EPI.NativeConormalRatio
noncomputable section
set_option autoImplicit false
open Polynomial
universe u
variable {A B F R : Type u} [CommRing A] [CommRing B] [Field F] [CommRing R]

private theorem native_scaled_polynomial_clear
    (j : A →+* B) (a b : A) (x : B) (hx : (j a)^2 * x = j b)
    (P : Polynomial A) :
    j ((P.scaleRoots (a^2)).eval b) = (j a)^(2*P.natDegree) * P.eval₂ j x := by
  have hX : j b = j (a^2) * x :=
    hx.symm.trans (congrArg (fun t : B => t*x) (map_pow j a 2).symm)
  calc
    _ = (P.scaleRoots (a^2)).eval₂ j (j b) := by
      rw [Polynomial.eval₂_eq_eval_map,Polynomial.eval_map_apply]
    _ = (P.scaleRoots (a^2)).eval₂ j (j (a^2)*x) :=
      congrArg (fun t : B => (P.scaleRoots (a^2)).eval₂ j t) hX
    _ = (j (a^2))^P.natDegree * P.eval₂ j x :=
      Polynomial.scaleRoots_eval₂_mul j x (a^2)
    _ = _ := by rw [map_pow,pow_mul]

private theorem native_scaled_polynomial_eval_nonzero
    (ε : A →+* F) (a b : A) (ha : ε a = 0) (hb : ε b ≠ 0)
    (P : Polynomial A) (hP : ε P.leadingCoeff ≠ 0) :
    ε ((P.scaleRoots (a^2)).eval b) ≠ 0 := by
  rw [← Polynomial.eval_map_apply,Polynomial.map_scaleRoots _ _ _ hP,map_pow,ha,zero_pow (by decide : 2 ≠ 0),
    Polynomial.scaleRoots_zero,Polynomial.eval_smul,Polynomial.eval_pow,Polynomial.eval_X,smul_eq_mul,
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ε hP]
  exact mul_ne_zero hP (pow_ne_zero _ hb)

private theorem native_distinct_pole_orders_aux
    (j : A →+* B) (ε : A →+* F) (hj : Function.Injective j)
    (a H K : A) (ha : ε a = 0) (hK : ε K ≠ 0)
    (d e : ℕ) (hde : d < e) (u v : B)
    (hHclear : j H = (j a)^d * u) (hKclear : j K = (j a)^e * v)
    (huv : u+v = 0) : False := by
  have hEqMap : j (a^(e-d) * H + K) = 0 := by
    rw [map_add,map_mul,map_pow,hHclear,hKclear,← mul_assoc,← pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt hde),← mul_add,huv,mul_zero]
  have hEq : a^(e-d) * H + K = 0 := hj (hEqMap.trans (map_zero j).symm)
  have hEval : ε (a^(e-d) * H + K) = 0 := (congrArg ε hEq).trans (map_zero ε)
  rw [map_add,map_mul,map_pow,ha,zero_pow (by omega : e-d ≠ 0),zero_mul,zero_add] at hEval
  exact hK hEval

theorem actual_native_even_odd_pole_polynomial_independence
    (j : A →+* B) (ε : A →+* F) (hj : Function.Injective j)
    (a b c : A) (ha : ε a = 0) (hb : ε b ≠ 0) (hc : ε c ≠ 0)
    (x y : B) (hx : (j a)^2 * x = j b) (hy : (j a)^3 * y = j c)
    (P Q : Polynomial A)
    (hPlead : P ≠ 0 → ε P.leadingCoeff ≠ 0)
    (hQlead : Q ≠ 0 → ε Q.leadingCoeff ≠ 0)
    (h : P.eval₂ j x + Q.eval₂ j x * y = 0) :
    P = 0 ∧ Q = 0 := by
  let H := (P.scaleRoots (a^2)).eval b
  let K := c * (Q.scaleRoots (a^2)).eval b
  have hHclear : j H = (j a)^(2*P.natDegree) * P.eval₂ j x :=
    native_scaled_polynomial_clear j a b x hx P
  have hQclear : j ((Q.scaleRoots (a^2)).eval b) =
      (j a)^(2*Q.natDegree) * Q.eval₂ j x :=
    native_scaled_polynomial_clear j a b x hx Q
  have hKclear : j K = (j a)^(2*Q.natDegree+3) * (Q.eval₂ j x * y) := by
    change j (c * (Q.scaleRoots (a^2)).eval b) = _
    rw [map_mul,hQclear,← hy,pow_add]
    ring
  have hH (hP : P ≠ 0) : ε H ≠ 0 :=
    native_scaled_polynomial_eval_nonzero ε a b ha hb P (hPlead hP)
  have hK (hQ : Q ≠ 0) : ε K ≠ 0 := by
    change ε (c * (Q.scaleRoots (a^2)).eval b) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hc (native_scaled_polynomial_eval_nonzero ε a b ha hb Q (hQlead hQ))
  by_cases hP : P = 0
  · refine ⟨hP,?_⟩
    by_contra hQ
    have hEvalQ : Q.eval₂ j x * y = 0 := by simpa only [hP,eval₂_zero,zero_add] using h
    have hKzero : j K = 0 := hKclear.trans
      ((congrArg (fun t : B => (j a)^(2*Q.natDegree+3)*t) hEvalQ).trans (mul_zero _))
    exact hK hQ ((congrArg ε (hj (hKzero.trans (map_zero j).symm))).trans (map_zero ε))
  by_cases hQ : Q = 0
  · have hEvalP : P.eval₂ j x = 0 := by simpa only [hQ,eval₂_zero,zero_mul,add_zero] using h
    have hHzero : j H = 0 := hHclear.trans
      ((congrArg (fun t : B => (j a)^(2*P.natDegree)*t) hEvalP).trans (mul_zero _))
    exact (hH hP ((congrArg ε (hj (hHzero.trans (map_zero j).symm))).trans (map_zero ε))).elim
  have hOrder : 2*P.natDegree ≠ 2*Q.natDegree+3 := by omega
  rcases lt_or_gt_of_ne hOrder with hd | hd
  · exact (native_distinct_pole_orders_aux j ε hj a H K ha (hK hQ)
        _ _ hd (P.eval₂ j x) (Q.eval₂ j x*y) hHclear hKclear h).elim
  · exact (native_distinct_pole_orders_aux j ε hj a K H ha (hH hP)
        _ _ hd (Q.eval₂ j x*y) (P.eval₂ j x) hKclear hHclear
        ((add_comm (Q.eval₂ j x*y) (P.eval₂ j x)).trans h)).elim

theorem actual_native_even_odd_pole_polynomial_independence_over_base
    (cR : R →+* A) (j : A →+* B) (ε : A →+* F)
    (hj : Function.Injective j) (hBase : Function.Injective (ε.comp cR))
    (a b c : A) (ha : ε a = 0) (hb : ε b ≠ 0) (hc : ε c ≠ 0)
    (x y : B) (hx : (j a)^2 * x = j b) (hy : (j a)^3 * y = j c)
    (P Q : Polynomial R)
    (h : P.eval₂ (j.comp cR) x + Q.eval₂ (j.comp cR) x * y = 0) :
    P = 0 ∧ Q = 0 := by
  have hinj : Function.Injective cR := fun a b hab => hBase (congrArg ε hab)
  have hLead (L : Polynomial R) (hL : L.map cR ≠ 0) :
      ε (L.map cR).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_injective hinj]
    intro heq
    have hLC : L.leadingCoeff = 0 := hBase (heq.trans (map_zero (ε.comp cR)).symm)
    have hL0 : L = 0 := Polynomial.leadingCoeff_eq_zero.mp hLC
    exact hL (hL0 ▸ Polynomial.map_zero cR)
  have hh : (P.map cR).eval₂ j x + (Q.map cR).eval₂ j x * y = 0 := by
    rw [Polynomial.eval₂_map,Polynomial.eval₂_map]
    exact h
  obtain ⟨hP,hQ⟩ := actual_native_even_odd_pole_polynomial_independence j ε hj a b c ha hb hc x y hx hy
    (P.map cR) (Q.map cR) (hLead P) (hLead Q) hh
  exact ⟨(Polynomial.map_eq_zero_iff hinj).mp hP,(Polynomial.map_eq_zero_iff hinj).mp hQ⟩

end
end EPI.NativeConormalRatio
