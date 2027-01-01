import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

/-! Uniform two-relation saturation for the later ordinary subdivision
charts. Generalize the already verified fixed first second-chart
constant-term syzygy cancellation, without repeating that fixed proof.
The old coefficient a is held fixed. The only required test on the
SECOND relation is its actual constant term modulo a being regular.
This allows the successive exponents and the two reciprocal charts to
be handled on the original ring rather than recertified separately. -/
namespace EPI.Incidence.Coble.OrdinarySubdivision
noncomputable section
set_option autoImplicit false
open Polynomial
universe u
variable {A : Type u} [CommRing A]

theorem actual_uniform_two_relation_parameter_regular
    (a : A) (F G : (A[X])[X])
    (hF₀ : F.constantCoeff = C a) (ha : IsLeftRegular a)
    (hG₀ : IsLeftRegular
      (G.constantCoeff.map (Ideal.Quotient.mk (Ideal.span {a})))) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {F,G}) (X : (A[X])[X])) := by
  let I : Ideal ((A[X])[X]) := Ideal.span {F,G}
  let ε : (A[X])[X] →+* A[X] := Polynomial.constantCoeff
  have hF : ε F = C a := hF₀
  have hεX : ε (X : (A[X])[X]) = 0 := by
    change (X : (A[X])[X]).coeff 0 = 0
    simp
  have hCa : IsLeftRegular (C a : A[X]) := by
    intro P Q h
    ext i
    exact ha (by simpa only [coeff_C_mul] using congrArg (fun p : A[X] => p.coeff i) h)
  let Q := A ⧸ Ideal.span {a}
  let q : A →+* Q := Ideal.Quotient.mk (Ideal.span {a})
  have hqa : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have hGregular : IsLeftRegular ((ε G).map q) := hG₀
  change IsLeftRegular (Ideal.Quotient.mk I (X : (A[X])[X]))
  have hCancel : ∀ z : ((A[X])[X] ⧸ I),
      Ideal.Quotient.mk I (X : (A[X])[X]) * z = 0 → z = 0 := by
    intro z hz
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
    have hp0 : Ideal.Quotient.mk I ((X : (A[X])[X])*P) = 0 := by
      rw [map_mul]
      exact hz
    have hm : (X : (A[X])[X])*P ∈ Ideal.span {F,G} :=
      Ideal.Quotient.eq_zero_iff_mem.mp hp0
    obtain ⟨H,J,hEq⟩ := Ideal.mem_span_pair.mp hm
    have h0 := congrArg ε hEq
    simp only [map_add,map_mul,hF,hεX,zero_mul] at h0
    have hJmap : (ε J).map q = 0 := by
      have hmod := congrArg (fun p : A[X] => p.map q) h0
      simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
        hqa,C_0,mul_zero,zero_add,Polynomial.map_zero] at hmod
      have htmp : (ε G).map q * (ε J).map q = 0 :=
        (mul_comm _ _).trans hmod
      exact (isLeftRegular_iff_right_eq_zero_of_mul.mp hGregular) _ htmp
    have hJdiv : C a ∣ ε J := (C_dvd_iff_dvd_coeff a (ε J)).mpr (fun i => by
      have hi := congrArg (fun p : Q[X] => p.coeff i) hJmap
      simp only [coeff_map,coeff_zero] at hi
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hi))
    obtain ⟨W,hW⟩ := hJdiv
    have hH : ε H = -(ε G) * W := by
      apply hCa
      calc
        C a * ε H = ε H * C a + ε J * (ε G) - ε J * (ε G) := by ring
        _ = C a * (-(ε G) * W) := by rw [h0,hW]; ring
    let H' := H + G * C W
    let J' := J - F * C W
    have hεW : ε (C W) = W := coeff_C_zero
    have hH' : ε H' = 0 := by
      change ε (H + G * C W) = 0
      rw [map_add,map_mul,hH,hεW]
      ring
    have hJ' : ε J' = 0 := by
      change ε (J - F * C W) = 0
      rw [map_sub,map_mul,hF,hW,hεW,sub_self]
    have hH₀ : H'.coeff 0 = 0 := hH'
    have hJ₀ : J'.coeff 0 = 0 := hJ'
    obtain ⟨H₁,hH₁⟩ := (Polynomial.X_dvd_iff (f:=H')).mpr hH₀
    obtain ⟨J₁,hJ₁⟩ := (Polynomial.X_dvd_iff (f:=J')).mpr hJ₀
    have hAdj : H' * F + J' * G = X * P := by
      change (H+G*C W)*F+(J-F*C W)*G = _
      calc
        _ = H*F+J*G := by ring
        _ = _ := hEq
    have hP : P = H₁*F+J₁*G := by
      apply (Polynomial.isRegular_X.left : IsLeftRegular (X : (A[X])[X]))
      calc
        X*P = H'*F+J'*G := hAdj.symm
        _ = X*(H₁*F+J₁*G) := by rw [hH₁,hJ₁]; ring
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_pair.mpr ⟨H₁,J₁,hP.symm⟩)
  intro z w hzw
  change Ideal.Quotient.mk I (X : (A[X])[X]) * z =
    Ideal.Quotient.mk I (X : (A[X])[X]) * w at hzw
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨Q',rfl⟩ := Ideal.Quotient.mk_surjective w
  let k : (A[X])[X] →+* ((A[X])[X] ⧸ I) := Ideal.Quotient.mk I
  have hzw' : k X * k P = k X * k Q' := hzw
  have hProd : k (X*P) = k (X*Q') :=
    (map_mul k X P).trans (hzw'.trans (map_mul k X Q').symm)
  have hDist : (X : (A[X])[X]) * (P-Q') = X*P-X*Q' := mul_sub X P Q'
  have hDiff : k (X*(P-Q')) = 0 :=
    (congrArg k hDist).trans ((map_sub k (X*P) (X*Q')).trans (sub_eq_zero.mpr hProd))
  have hZero : k (P-Q') = 0 :=
    hCancel (k (P-Q')) ((map_mul k X (P-Q')).symm.trans hDiff)
  exact sub_eq_zero.mp ((map_sub k P Q').symm.trans hZero)


end
end EPI.Incidence.Coble.OrdinarySubdivision
