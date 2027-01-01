import EPIPaperISexticOriginalCobleActualAChartDualPolynomialReadback

/-! Choose one actual Laurent representative of A_0^6 times the marked
directional derivative in the canonical old normalization chart. At both
true branches the zero-order numerator vanishes, and the usual fraction
residue is the literal velocity scalar of the chosen original DVR arc. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev f := (actualImageFactorRing K).comp (Ideal.Quotient.mk (affineImageIdeal K))
private abbrev P := originalCobleEulerAllBranchPolynomial K

def originalCobleEulerActualLaurentNumerator (v : Fin 10 → K × K) (i : Fin 10) : SrcA K :=
  (aChartT K)^12 * f K (originalCobleEulerDVRDirectionalPolynomial K v i)

omit [CharZero K] [IsAlgClosed K] in
private theorem actualCobleParamFormA_six {D : Type u} [CommRing D] (e : K →+* D) (a : D) :
    (paramPolynomial e a (formA K))^6 = a^12 := by
  simp only [formA,map_mul,map_pow,param_X,param_Z,one_pow,mul_one,← pow_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleEulerActualLaurentNumerator_read (v : Fin 10 → K × K) (i : Fin 10) :
    originalCobleEulerActualLaurentNumerator K v i =
      (paramPolynomial (algebraMap K (SrcA K)) (aChartT K) (formA K))^6 *
        f K (originalCobleEulerDVRDirectionalPolynomial K v i) :=
  congrArg (fun d => d * f K (originalCobleEulerDVRDirectionalPolynomial K v i))
    (actualCobleParamFormA_six K (algebraMap K (SrcA K)) (aChartT K)).symm

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleEulerActualLaurentNumerator_has_repr (v : Fin 10 → K × K) (i : Fin 10) :
    ∃ (n : ℕ) (p : K[X]), actualAChartXZPolynomial K p =
      originalCobleEulerActualLaurentNumerator K v i *
        actualAChartXZPolynomial K (Polynomial.X^n) := by
  let _ : Algebra (SrcZ K) (SrcA K) := (zToA K).toAlgebra
  let _ : IsLocalization.Away (zCoord K) (SrcA K) := AChart_localization K
  let N := originalCobleEulerActualLaurentNumerator K v i
  obtain ⟨n,w,h⟩ := IsLocalization.Away.surj (zCoord K) N
  obtain ⟨p,rfl⟩ := zPoly_surjective K w
  refine ⟨n,p,?_⟩
  have hd : actualAChartXZPolynomial K (Polynomial.X^n) = (aChartT K)^n :=
    (map_pow (actualAChartXZPolynomial K) Polynomial.X n).trans
      (congrArg (fun r : SrcA K => r^n) (actualAChartXZPolynomial_X K))
  exact h.symm.trans (congrArg (fun z => N*z) hd.symm)

omit [CharZero K] [IsAlgClosed K] in
private theorem actualCobleDual_snd_mul (x y : TrivSqZeroExt K K) :
    (x*y).snd = x.fst*y.snd+x.snd*y.fst := rfl

theorem originalCobleEulerActualLaurentNumerator_repr_at_branch
    (v : Fin 10 → K × K) (i : Fin 10) (b : Bool) (n : ℕ) (p : K[X])
    (hRep : actualAChartXZPolynomial K p = originalCobleEulerActualLaurentNumerator K v i *
      actualAChartXZPolynomial K (Polynomial.X^n)) :
    let j : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
    let a := originalCobleEulerAllBranchParameter K j
    let d : K[X] := Polynomial.X^n
    p.eval a = 0 ∧ d.eval a ≠ 0 ∧
      p.derivative.eval a / (d.eval a * ((P K).derivative.eval a)^2) =
        originalCobleDVRActualEulerBranchValue K v j := by
  let j : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
  let a := originalCobleEulerAllBranchParameter K j
  let ha₀ : a ≠ 0 :=
    EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) j
  let ha := isUnit_iff_ne_zero.mpr ha₀
  let E := originalCobleAChartDualEvaluation K a ha
  let Z := originalCobleEulerDVRPlaneBranchDual K i b
  let D := originalCobleEulerDVRDirectionalPolynomial K v i
  let d : K[X] := Polynomial.X^n
  let N := originalCobleEulerActualLaurentNumerator K v i
  let Q := ((P K).derivative.eval a)^2
  let w := (Z D).snd
  have hD : E (f K D) = Z D :=
    (originalCobleAChartDualEvaluation_actual_image K a ha ((Ideal.Quotient.mk (affineImageIdeal K)) D)).trans
      (RingHom.congr_fun (originalCobleEulerDVRPlaneBranchDual_is_actual_jet K i b) D).symm
  have hDz : (Z D).fst = 0 := originalCobleEulerDVRDirectionalJet_const_zero K v i b
  have ht : E (aChartT K) = (a,1) :=
    (congrArg (fun z => E z) (actualAChartXZPolynomial_X K).symm).trans
      (by simpa only [Polynomial.eval_X,Polynomial.derivative_X,Polynomial.eval_one] using
        originalCobleAChartDualEvaluation_polynomial_coefficients K a ha (Polynomial.X : K[X]))
  let fst := (TrivSqZeroExt.fstHom K K K).toRingHom
  have hpow : (E ((aChartT K)^12)).fst = a^12 := by
    change (fst.comp E.toRingHom) ((aChartT K)^12) = a^12
    exact (map_pow (fst.comp E.toRingHom) (aChartT K) 12).trans
      (congrArg (fun z : K => z^12) (congrArg (fun z : TrivSqZeroExt K K => z.fst) ht))
  have hNpair : E N = E ((aChartT K)^12) * Z D :=
    (map_mul E.toRingHom _ _).trans (congrArg (fun z => E ((aChartT K)^12) * z) hD)
  have hN₀ : (E N).fst = 0 := by
    rw [hNpair,TrivSqZeroExt.fst_mul,hDz,mul_zero]
  have hN₁ : (E N).snd = a^12*w := by
    rw [hNpair,actualCobleDual_snd_mul,hDz,hpow,mul_zero,add_zero]
  have hdjet : E (actualAChartXZPolynomial K d) = (d.eval a,d.derivative.eval a) :=
    originalCobleAChartDualEvaluation_polynomial_coefficients K a ha d
  have hpjet : E (actualAChartXZPolynomial K p) = (p.eval a,p.derivative.eval a) :=
    originalCobleAChartDualEvaluation_polynomial_coefficients K a ha p
  have hErep : E (actualAChartXZPolynomial K p) = E N * E (actualAChartXZPolynomial K d) :=
    (congrArg (fun x : SrcA K => E x) hRep).trans (map_mul E.toRingHom _ _)
  have hp₀ : p.eval a = 0 := by
    have h := (congrArg (fun x : TrivSqZeroExt K K => x.fst) (hpjet.symm.trans hErep))
    change p.eval a = (E N * E (actualAChartXZPolynomial K d)).fst at h
    exact h.trans (by rw [TrivSqZeroExt.fst_mul,hN₀,zero_mul])
  have hp₁ : p.derivative.eval a = (a^12*w) * d.eval a := by
    have h := (congrArg (fun x : TrivSqZeroExt K K => x.snd) (hpjet.symm.trans hErep))
    change p.derivative.eval a = (E N * E (actualAChartXZPolynomial K d)).snd at h
    refine h.trans ?_
    rw [actualCobleDual_snd_mul,hN₀,hN₁,zero_mul,zero_add]
    exact congrArg (fun z : TrivSqZeroExt K K => (a^12*w) * z.fst) hdjet
  have hd₀ : d.eval a ≠ 0 := (by
    simpa only [d,Polynomial.eval_pow,Polynomial.eval_X] using (pow_ne_zero n ha₀))
  have hScale : originalCobleEulerCoframeFieldScale K j = a^12/Q :=
    congrArg (fun z => z / Q) (actualCobleParamFormA_six K (RingHom.id K) a)
  have hjet : originalCobleEulerCoframeFieldScale K j * w = originalCobleDVRActualEulerBranchValue K v j :=
    originalCobleEulerDVRDirectionalJet_scaled K v i b
  refine ⟨hp₀,hd₀,?_⟩
  change p.derivative.eval a / (d.eval a * Q) = _
  rw [hp₁,mul_comm (a^12*w) (d.eval a),mul_div_mul_left _ _ hd₀]
  have hc : (a^12*w)/Q = (a^12/Q)*w := by
    rw [mul_comm (a^12) w,mul_div_assoc,mul_comm]
  exact hc.trans ((congrArg (fun z => z*w) hScale.symm).trans hjet)

end EPIPaperISexticProj.E0AlgebraicSpecialization
