import EPIPaperISexticOriginalCobleWKernelChart

/-! §13.3 Cartier generator on the genuine old arm of the actual
normalized seam. Vanishing on W gives a unique old coefficient after
division by the same regular normal parameter v. -/
noncomputable section
namespace EPIPaperISexticProj
open Polynomial
universe u
variable (K : Type u) [Field K]

local instance originalCobleSeamOldCartierRing : CommRing (OriginalCobleSeamRing K) :=
  inferInstanceAs (CommRing (Polynomial (Polynomial (Polynomial K))))

theorem originalCobleStrictNormal_mul_injective :
    Function.Injective (fun x : OriginalCobleSeamOldArm K => originalCobleSeamStrictNormal K * x) := by
  intro a b hab
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective b
  let v : OriginalCobleSeamRing K := Polynomial.X
  let d : OriginalCobleSeamRing K := Polynomial.C (originalCobleSeamGraph K)
  let m := Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K)
  have h : m (v*p) = m (v*q) := (map_mul m v p).trans (hab.trans (map_mul m v q).symm)
  have hm : v*(p-q) ∈ originalCobleSeamStrictArmIdeal K := by
    rw [mul_sub]
    exact Ideal.Quotient.eq.mp h
  have hdiv : d ∣ v*(p-q) :=
    (Ideal.mem_span_singleton (x := v*(p-q)) (y := d)).mp hm
  obtain ⟨r,hr⟩ := hdiv
  have hℓ : originalCobleSeamGraph K ≠ 0 := by
    intro hℓ
    have hh : (Polynomial.X : OriginalCobleSeamBase K) = Polynomial.C ((Polynomial.X : K[X])^2) :=
      sub_eq_zero.mp hℓ
    exact Polynomial.X_ne_C _ hh
  have hr₀ : r.eval 0 = 0 := by
    have he : (0 : OriginalCobleSeamBase K) = originalCobleSeamGraph K * r.eval 0 := by
      have hv := congrArg (Polynomial.eval (0 : OriginalCobleSeamBase K)) hr
      simpa only [v,d,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,zero_mul] using hv
    exact (mul_eq_zero.mp he.symm).resolve_left hℓ
  have hvr : v ∣ r := by
    have he := (Polynomial.dvd_iff_isRoot (a := (0 : OriginalCobleSeamBase K))).mpr hr₀
    simpa only [v,map_zero,sub_zero] using he
  obtain ⟨u,hu⟩ := hvr
  have hc : v*(p-q) = v*(d*u) :=
    hr.trans ((congrArg (fun w : OriginalCobleSeamRing K => d*w) hu).trans (by ring))
  have hcancel : p-q=d*u := mul_left_cancel₀ (show v ≠ 0 from Polynomial.X_ne_zero) hc
  apply Ideal.Quotient.eq.mpr
  exact (Ideal.mem_span_singleton (x := p-q) (y := d)).mpr ⟨u,hcancel⟩

/-- On the original local diagram, the coefficient in the (v) frame
is unique for every section vanishing on the W arm. -/
theorem originalCobleWKernel_oldCartierCoefficient
    (s : OriginalCobleSeamSpecialFiber K) (hs : originalCobleSeamToRuledArm K s = 0) :
    ∃! u : OriginalCobleSeamOldArm K,
      originalCobleSeamStrictNormal K * u = originalCobleSeamToStrictArm K s := by
  have h := (originalCobleWKernel_strict_image_iff K (originalCobleSeamToStrictArm K s)).mp
    ⟨s,hs,rfl⟩
  obtain ⟨u,hu⟩ := h
  exact ⟨u,hu.symm,fun t ht => originalCobleStrictNormal_mul_injective K (ht.trans hu)⟩

end EPIPaperISexticProj
