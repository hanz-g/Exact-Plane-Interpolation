import EPIPaperISexticOriginalCobleReesCenterTaylorData
import EPICobleActualNativeReesPolynomialReverse

/-! The genuine marked divided equation on each native chart does not
belong to the exceptional ideal. Evaluation on the original radius-zero
line is through the checked native polynomial readback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIOneMarkedRees EPIOneMarkedRees.Overlap
open EPIOneMarkedRees.IdealSections.Principal EPIOneMarkedRees.NativePolynomial

universe u
variable {K : Type u} [Field K]

private def radiusZeroValues (r : K) (j : Fin 2) : K :=
  if j = 0 then 0 else r

private def radiusZeroRead (p : K × K) (i : Fin 2) (r : K) : NativeChart p i →+* K :=
  (MvPolynomial.eval₂Hom (RingHom.id K) (radiusZeroValues r)).comp (chartToPolynomial p i)

private theorem radiusZeroRead_const (p : K × K) (i : Fin 2) (r v : K) :
    radiusZeroRead p i r (nativeCoeff p i (MvPolynomial.C v)) = v := by
  let e := MvPolynomial.eval₂Hom (RingHom.id K) (radiusZeroValues r)
  exact (congrArg e (chartToPolynomial_constant p i v)).trans (MvPolynomial.eval₂Hom_C _ _ v)

private theorem radiusZeroRead_radius (p : K × K) (i : Fin 2) (r : K) :
    radiusZeroRead p i r (nativeCoeff p i (markedGenerator p i)) = 0 := by
  let e := MvPolynomial.eval₂Hom (RingHom.id K) (radiusZeroValues r)
  have h := (chartToPolynomial_marked p i i).trans (ite_eq_left rfl)
  exact (congrArg e h).trans ((MvPolynomial.eval₂Hom_X' _ _ (0 : Fin 2)).trans (ite_eq_left rfl))

private theorem radiusZeroRead_ratio (p : K × K) (i : Fin 2) (r : K) :
    radiusZeroRead p i r (chartRatio p i) = r := by
  let e := MvPolynomial.eval₂Hom (RingHom.id K) (radiusZeroValues r)
  exact (congrArg e (chartToPolynomial_ratio p i)).trans
    ((MvPolynomial.eval₂Hom_X' _ _ (1 : Fin 2)).trans
      (ite_eq_right (by decide : (1 : Fin 2) ≠ 0)))

private theorem radiusZeroRead_remainder (p : K × K) (i : Fin 2) (r : K)
    (a b w : NativeChart p i) :
    let c : K →+* NativeChart p i := (nativeCoeff p i).comp MvPolynomial.C
    let t := nativeCoeff p i (markedGenerator p i)
    let f := radiusZeroRead p i r
    f (literalOriginalY0Quadratic (c p.1) (c p.2) a b + t*w) =
      literalOriginalY0Quadratic p.1 p.2 (f a) (f b) := by
  let c : K →+* NativeChart p i := (nativeCoeff p i).comp MvPolynomial.C
  let t := nativeCoeff p i (markedGenerator p i)
  let f := radiusZeroRead p i r
  have h₁ : f (c p.1) = p.1 := radiusZeroRead_const p i r p.1
  have h₂ : f (c p.2) = p.2 := radiusZeroRead_const p i r p.2
  have h₀ : f t = 0 := radiusZeroRead_radius p i r
  change f (literalOriginalY0Quadratic (c p.1) (c p.2) a b + t*w) =
    literalOriginalY0Quadratic p.1 p.2 (f a) (f b)
  simp only [literalOriginalY0Quadratic, literalOriginalY0QuadUU, literalOriginalY0QuadUV,
    literalOriginalY0QuadVV, map_add, map_mul, map_sub, map_pow, map_ofNat, h₁, h₂, h₀,
    zero_mul, add_zero]

private theorem residue_of_mem_radius (p : K × K) (i : Fin 2) (r : K) (G : NativeChart p i)
    (hG : G ∈ Ideal.span {nativeCoeff p i (markedGenerator p i)}) :
    radiusZeroRead p i r G = 0 := by
  let f := radiusZeroRead p i r
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hG
  have h₀ : f (nativeCoeff p i (markedGenerator p i)) = 0 := radiusZeroRead_radius p i r
  change f G = 0
  rw [hz, map_mul, h₀, zero_mul]

variable [CharZero K]

private theorem quadratic_coefficients_of_test (a b c : K)
    (h : ∀ r : K, a + b*r + c*r^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : a = 0 := by simpa using h 0
  have h₁ : b+c = 0 := by simpa [ha] using h 1
  have h₂ : -b+c = 0 :=
    (show -b+c = a + b*(-1) + c*(-1)^2 by rw [ha]; ring).trans (h (-1))
  have hc₂ : (2 : K)*c = 0 := by
    calc
      _ = (b+c)+(-b+c) := by ring
      _ = 0 := by rw [h₁,h₂,add_zero]
  have hc : c = 0 := (mul_eq_zero.mp hc₂).resolve_left two_ne_zero
  exact ⟨ha,by simpa [hc] using h₁,hc⟩

variable (K) [IsAlgClosed K]

theorem originalCobleNativeLeftResidual_not_mem (k : Fin 10)
    (w : NativeChart (originalCobleReesCenter K k) 0) :
    let p := originalCobleReesCenter K k
    let c : K →+* NativeChart p 0 := (nativeCoeff p 0).comp MvPolynomial.C
    let t := nativeCoeff p 0 (markedGenerator p 0)
    literalOriginalY0Quadratic (c p.1) (c p.2) 1 (leftRatio p) + t*w ∉ Ideal.span {t} := by
  let p := originalCobleReesCenter K k
  let c : K →+* NativeChart p 0 := (nativeCoeff p 0).comp MvPolynomial.C
  let t := nativeCoeff p 0 (markedGenerator p 0)
  let G := literalOriginalY0Quadratic (c p.1) (c p.2) 1 (leftRatio p) + t*w
  change G ∉ Ideal.span ({t} : Set (NativeChart p 0))
  intro hG
  have htest (r : K) : literalOriginalY0Quadratic p.1 p.2 1 r = 0 := by
    have hr : radiusZeroRead p 0 r (leftRatio p) = r := radiusZeroRead_ratio p 0 r
    have hh := radiusZeroRead_remainder p 0 r 1 (leftRatio p) w
    change radiusZeroRead p 0 r G =
      literalOriginalY0Quadratic p.1 p.2 (radiusZeroRead p 0 r 1)
        (radiusZeroRead p 0 r (leftRatio p)) at hh
    rw [map_one,hr] at hh
    exact hh.symm.trans (residue_of_mem_radius p 0 r G hG)
  have hq := quadratic_coefficients_of_test
    (literalOriginalY0QuadUU p.1 p.2) (literalOriginalY0QuadUV p.1 p.2)
    (literalOriginalY0QuadVV p.1 p.2) (fun r => by
      simpa only [literalOriginalY0Quadratic,one_pow,mul_one] using htest r)
  exact originalCobleReesCenter_quadratic_nonzero K k hq

theorem originalCobleNativeRightResidual_not_mem (k : Fin 10)
    (w : NativeChart (originalCobleReesCenter K k) 1) :
    let p := originalCobleReesCenter K k
    let c : K →+* NativeChart p 1 := (nativeCoeff p 1).comp MvPolynomial.C
    let t := nativeCoeff p 1 (markedGenerator p 1)
    literalOriginalY0Quadratic (c p.1) (c p.2) (rightRatio p) 1 + t*w ∉ Ideal.span {t} := by
  let p := originalCobleReesCenter K k
  let c : K →+* NativeChart p 1 := (nativeCoeff p 1).comp MvPolynomial.C
  let t := nativeCoeff p 1 (markedGenerator p 1)
  let G := literalOriginalY0Quadratic (c p.1) (c p.2) (rightRatio p) 1 + t*w
  change G ∉ Ideal.span ({t} : Set (NativeChart p 1))
  intro hG
  have htest (r : K) : literalOriginalY0Quadratic p.1 p.2 r 1 = 0 := by
    have hr : radiusZeroRead p 1 r (rightRatio p) = r := radiusZeroRead_ratio p 1 r
    have hh := radiusZeroRead_remainder p 1 r (rightRatio p) 1 w
    change radiusZeroRead p 1 r G =
      literalOriginalY0Quadratic p.1 p.2 (radiusZeroRead p 1 r (rightRatio p))
        (radiusZeroRead p 1 r 1) at hh
    rw [map_one,hr] at hh
    exact hh.symm.trans (residue_of_mem_radius p 1 r G hG)
  have hq := quadratic_coefficients_of_test
    (literalOriginalY0QuadVV p.1 p.2) (literalOriginalY0QuadUV p.1 p.2)
    (literalOriginalY0QuadUU p.1 p.2) (fun r => by
      have h := htest r
      unfold literalOriginalY0Quadratic at h
      calc
        _ = literalOriginalY0QuadUU p.1 p.2*r^2 +
            literalOriginalY0QuadUV p.1 p.2*r*1 + literalOriginalY0QuadVV p.1 p.2*1^2 := by ring
        _ = 0 := h)
  exact originalCobleReesCenter_quadratic_nonzero K k ⟨hq.2.2,hq.2.1,hq.1⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
