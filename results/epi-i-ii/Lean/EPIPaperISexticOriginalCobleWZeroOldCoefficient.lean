import EPIPaperISexticOriginalCobleOldCartierFrame

/-! §13.3: the actual coefficient in the old seam frame on the original
normalized central chart. Both restrictions, the special chart class, and the
symbol v are from the verified seam chart. -/
noncomputable section
namespace EPIPaperISexticProj
open Polynomial
universe u
variable (K : Type u) [Field K]

local instance originalCobleOldCoefficientRing : CommRing (OriginalCobleSeamRing K) :=
  inferInstanceAs (CommRing (Polynomial (Polynomial (Polynomial K))))

/-- Division by v on the old arm, defined on the actual W-zero sections. -/
def originalCobleWZeroOldCoefficient (s : OriginalCobleSeamSpecialFiber K)
    (hs : originalCobleSeamToRuledArm K s = 0) : OriginalCobleSeamOldArm K :=
  (originalCobleWKernel_oldCartierCoefficient K s hs).exists.choose

theorem originalCobleWZeroOldCoefficient_spec (s : OriginalCobleSeamSpecialFiber K)
    (hs : originalCobleSeamToRuledArm K s = 0) :
    originalCobleSeamStrictNormal K * originalCobleWZeroOldCoefficient K s hs =
      originalCobleSeamToStrictArm K s :=
  (originalCobleWKernel_oldCartierCoefficient K s hs).exists.choose_spec

private theorem originalCobleWZero_mk_xmul (p : OriginalCobleSeamRing K) :
    originalCobleSeamToRuledArm K
      (Ideal.Quotient.mk (originalCobleSeamSpecialIdeal K) (Polynomial.X * p)) = 0 := by
  change Ideal.Quotient.mk (originalCobleSeamRuledArmIdeal K) (Polynomial.X * p) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (Ideal.mem_span_singleton (x := Polynomial.X * p) (y := Polynomial.X)).mpr ⟨p, rfl⟩

private theorem originalCobleOld_mk_xmul (p : OriginalCobleSeamRing K) :
    originalCobleSeamToStrictArm K
      (Ideal.Quotient.mk (originalCobleSeamSpecialIdeal K) (Polynomial.X * p)) =
      originalCobleSeamStrictNormal K * Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K) p := by
  change Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K) (Polynomial.X * p) =
    Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K) Polynomial.X *
      Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K) p
  exact map_mul (Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K)) _ _

/-- The coefficient is the old class of p exactly when the original special
section is the class of v*p. In particular it is independent of the chosen
polynomial representative of the old-arm class. -/
theorem originalCobleWZeroOldCoefficient_mk_iff (s : OriginalCobleSeamSpecialFiber K)
    (hs : originalCobleSeamToRuledArm K s = 0) (p : OriginalCobleSeamRing K) :
    originalCobleWZeroOldCoefficient K s hs =
        Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K) p ↔
      s = Ideal.Quotient.mk (originalCobleSeamSpecialIdeal K) (Polynomial.X * p) := by
  constructor
  · intro h
    apply originalCobleSeamArmRestrictions_injective K
    exact Prod.ext (hs.trans (originalCobleWZero_mk_xmul K p).symm)
      ((originalCobleWZeroOldCoefficient_spec K s hs).symm.trans
        ((congrArg (fun x : OriginalCobleSeamOldArm K =>
          originalCobleSeamStrictNormal K * x) h).trans (originalCobleOld_mk_xmul K p).symm))
  · intro h
    apply originalCobleStrictNormal_mul_injective K
    exact (originalCobleWZeroOldCoefficient_spec K s hs).trans
      ((congrArg (originalCobleSeamToStrictArm K) h).trans (originalCobleOld_mk_xmul K p))

/-- Zero of the coefficient detects zero on the entire normalized central
chart, for sections whose restriction to the true ruled arm is zero. -/
theorem originalCobleWZeroOldCoefficient_eq_zero_iff (s : OriginalCobleSeamSpecialFiber K)
    (hs : originalCobleSeamToRuledArm K s = 0) :
    originalCobleWZeroOldCoefficient K s hs = 0 ↔ s = 0 := by
  have h := originalCobleWZeroOldCoefficient_mk_iff K s hs 0
  simpa only [mul_zero, map_zero] using h

end EPIPaperISexticProj
