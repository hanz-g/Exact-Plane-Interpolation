import EPIPaperISexticOriginalCobleOldArmComplement
import EPIPaperISexticOriginalCubicRemainder
import EPIPaperISexticOriginalAffineEquationVanishing
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! True V-chart residual on the original single marked point. A factorization
by t² supplies membership in the puncture contraction, without asserting
regularity or cancellation of the residual. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIOneMarkedRees EPIOneMarkedRees.Overlap
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleNativeRightMark (k : Fin 10) : K × K :=
  (originalCobleOldRosterA K k, originalCobleOldRosterB K k)

abbrev OriginalCobleNativeRightRing (k : Fin 10) :=
  NativeChart (originalCobleNativeRightMark K k) 1

abbrev originalCobleNativeRightRadius (k : Fin 10) : OriginalCobleNativeRightRing K k :=
  nativeCoeff (originalCobleNativeRightMark K k) 1 (markedGenerator (originalCobleNativeRightMark K k) 1)

abbrev originalCobleNativeRightScalar (k : Fin 10) : K →+* OriginalCobleNativeRightRing K k :=
  (nativeCoeff (originalCobleNativeRightMark K k) 1).comp MvPolynomial.C

def originalCobleNativeRightResidual (k : Fin 10) (w : OriginalCobleNativeRightRing K k) :
    OriginalCobleNativeRightRing K k :=
  let p := originalCobleNativeRightMark K k
  let q := originalCobleNativeRightScalar K k
  literalOriginalY0Quadratic (q p.1) (q p.2) (rightRatio p) 1 +
    originalCobleNativeRightRadius K k * w

private theorem map_actual_quadratic {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (a b x y : A) :
    f (literalOriginalY0Quadratic a b x y) =
      literalOriginalY0Quadratic (f a) (f b) (f x) (f y) := by
  simp only [literalOriginalY0Quadratic,literalOriginalY0QuadUU,literalOriginalY0QuadUV,
    literalOriginalY0QuadVV,map_add,map_sub,map_mul,map_pow,map_ofNat]

theorem originalCobleNativeRightResidual_nonmem_excluded_prime (k : Fin 10) (d : K)
    (w : OriginalCobleNativeRightRing K k)
    (P : Ideal (OriginalCobleNativeRightRing K k)) [P.IsPrime]
    (ht : originalCobleNativeRightRadius K k ∈ P)
    (hr : rightRatio (originalCobleNativeRightMark K k) + originalCobleNativeRightScalar K k d ∈ P)
    (hn : literalOriginalY0Quadratic (originalCobleOldRosterA K k) (originalCobleOldRosterB K k)
      (-d) 1 ≠ 0) :
    originalCobleNativeRightResidual K k w ∉ P := by
  let p := originalCobleNativeRightMark K k
  let c := originalCobleNativeRightScalar K k
  let f : OriginalCobleNativeRightRing K k →+*
      (OriginalCobleNativeRightRing K k ⧸ P) := Ideal.Quotient.mk P
  have ht₀ : f (originalCobleNativeRightRadius K k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have hr₀ : f (rightRatio p) + f (c d) = 0 :=
    (map_add f (rightRatio p) (c d)).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  have hr₁ : f (rightRatio p) = -f (c d) := by
    calc
      _ = (f (rightRatio p) + f (c d)) - f (c d) := (add_sub_cancel_right _ _).symm
      _ = _ := by rw [hr₀,zero_sub]
  have hF : f (originalCobleNativeRightResidual K k w) =
      (f.comp c) (literalOriginalY0Quadratic p.1 p.2 (-d) 1) := by
    change f (literalOriginalY0Quadratic (c p.1) (c p.2) (rightRatio p) 1 +
      originalCobleNativeRightRadius K k * w) = _
    rw [map_add,map_mul,ht₀,zero_mul,add_zero,map_actual_quadratic,hr₁,map_one]
    exact (show (f.comp c) (literalOriginalY0Quadratic p.1 p.2 (-d) 1) =
      literalOriginalY0Quadratic (f (c p.1)) (f (c p.2)) (-f (c d)) 1 from by
        simpa only [RingHom.comp_apply,map_neg,map_one] using
          map_actual_quadratic (f.comp c) p.1 p.2 (-d) 1).symm
  intro hG
  have hz : (f.comp c) (literalOriginalY0Quadratic p.1 p.2 (-d) 1) = 0 :=
    hF.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hG)
  exact hn ((f.comp c).injective (hz.trans (map_zero (f.comp c)).symm))

theorem originalCobleNativeRightResidual_mem_puncture_contraction (k : Fin 10)
    (w : OriginalCobleNativeRightRing K k)
    (hF : nativeCoeff (originalCobleNativeRightMark K k) 1 (literalOriginalY0Equation K) =
      (originalCobleNativeRightRadius K k)^2 * originalCobleNativeRightResidual K k w) :
    let B := OriginalCobleNativeRightRing K k
    let t := originalCobleNativeRightRadius K k
    let f := algebraMap B (Localization.Away t)
    originalCobleNativeRightResidual K k w ∈
      (Ideal.span {f (nativeCoeff (originalCobleNativeRightMark K k) 1
        (literalOriginalY0Equation K))}).comap f := by
  let B := OriginalCobleNativeRightRing K k
  let t : B := originalCobleNativeRightRadius K k
  let f : B →+* Localization.Away t := algebraMap B (Localization.Away t)
  let E := nativeCoeff (originalCobleNativeRightMark K k) 1 (literalOriginalY0Equation K)
  let J : Ideal (Localization.Away t) := Ideal.span {f E}
  let G := originalCobleNativeRightResidual K k w
  have h0 : f E ∈ J := Ideal.mem_span_singleton_self _
  have hE : E = t^2 * G := hF
  rw [hE,map_mul,map_pow] at h0
  obtain ⟨u,hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t
  have hM := Ideal.mul_mem_left J ((↑(u⁻¹) : Localization.Away t)^2) h0
  have hu₁ : (↑(u⁻¹) : Localization.Away t)^2 * (↑u : Localization.Away t)^2 = 1 := by
    rw [← mul_pow,Units.inv_mul,one_pow]
  change f G ∈ J
  have hu' : (u : Localization.Away t) = f t := hu
  rw [← hu',← mul_assoc,hu₁,one_mul] at hM
  exact hM

end EPIPaperISexticProj.E0AlgebraicSpecialization
