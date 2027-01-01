import EPI.SeamAlong

/-! Clearing denominators at the two axes. Nonvanishing at the two endpoints suffices for cancellation, even for forms of different degrees. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

theorem Along.cancel (h : IsRelPrime (Cusp.axis K) p) (l : Along m (inc p * a)) :
    Along m a := by
  obtain ⟨u,v,z,w⟩ := l
  exact ⟨u*p,v,z.mul_right h,by rw [map_mul,mul_assoc,w]⟩

theorem along_mul (h : IsRelPrime (Cusp.axis K) p) :
    Along m (inc p * a) ↔ Along m a := by
  refine ⟨Along.cancel h,fun l => ?_⟩
  simpa using (Along.regular p).mul l

theorem Along.cancel_axis (l : Along (m+n) (inc (Cusp.axis K) ^ m * a)) : Along n a := by
  obtain ⟨u,v,z,w⟩ := l
  refine ⟨u,v,z,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero m (inc_ne (axis_nonzero K)))
  rw [pow_add,mul_assoc,map_mul (inc (K:=K)) (Cusp.axis K ^ m),map_pow] at w
  rwa [mul_left_comm (inc (Cusp.axis K) ^ m)]

theorem rel_axis (l : eval ![0,1] p ≠ 0) (h : eval ![1,0] p ≠ 0) :
    IsRelPrime (Cusp.axis K) p := by
  refine IsRelPrime.mul_left (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr ?_)
    (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr ?_)
  · intro a
    apply l
    simpa using map_dvd (eval ![(0:K),1]) a
  intro a
  apply h
  simpa using map_dvd (eval ![(1:K),0]) a

theorem rel_chart (o : Marked.Open x) : IsRelPrime (Cusp.axis K) (V x 0) := by
  apply rel_axis
  · rw [v_start];exact o.base
  rw [v_end];exact one_ne_zero

theorem chart_ne (x : Point K) : V x 0 ≠ 0 := by
  intro h
  have t := v_end x
  rw [h,map_zero] at t
  exact zero_ne_one t

theorem rel_nodes (e : FieldOfDefinition →+* K) :
    IsRelPrime (Cusp.axis K) (finite (point e)) := by
  apply rel_axis
  · rw [(endpoints_finite _).1];exact pairs_ne e
  rw [(endpoints_finite _).2];exact one_ne_zero

end
end EPI.Incidence.Coble.Seam
