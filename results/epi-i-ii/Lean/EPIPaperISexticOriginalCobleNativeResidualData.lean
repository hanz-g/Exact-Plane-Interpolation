import EPIPaperISexticOriginalCobleNativeReesSexticFactor
import EPIPaperISexticOriginalCobleNativeResidualNonmem

/-! The factor and residual nonmembership refer to the very same native
equation, chart, and witness at every original marking. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIOneMarkedRees EPIOneMarkedRees.Overlap
open EPIOneMarkedRees.IdealSections.Principal

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleNativeResidual_data (k : Fin 10) (j : Fin 2) :
    let p := originalCobleReesCenter K k
    let φ := nativeCoeff p j
    let t := φ (markedGenerator p j)
    ∃ G : NativeChart p j, φ (literalOriginalY0Equation K) = t^2 * G ∧ G ∉ Ideal.span {t} := by
  let p := originalCobleReesCenter K k
  refine Fin.cases (motive := fun i : Fin 2 =>
    let φ := nativeCoeff p i
    let t := φ (markedGenerator p i)
    ∃ G : NativeChart p i, φ (literalOriginalY0Equation K) = t^2 * G ∧ G ∉ Ideal.span {t}) ?_ ?_ j
  · let φ := nativeCoeff p 0
    let c : K →+* NativeChart p 0 := φ.comp MvPolynomial.C
    let t := φ (markedGenerator p 0)
    obtain ⟨w,hw⟩ := originalCobleNativeLeftSexticFactor K k
    exact ⟨literalOriginalY0Quadratic (c p.1) (c p.2) 1 (leftRatio p) + t*w,
      hw, originalCobleNativeLeftResidual_not_mem K k w⟩
  · intro i
    have hi : i = 0 := (show ∀ z : Fin 1, z = 0 from by decide) i
    subst i
    let φ := nativeCoeff p 1
    let c : K →+* NativeChart p 1 := φ.comp MvPolynomial.C
    let t := φ (markedGenerator p 1)
    obtain ⟨w,hw⟩ := originalCobleNativeRightSexticFactor K k
    exact ⟨literalOriginalY0Quadratic (c p.1) (c p.2) (rightRatio p) 1 + t*w,
      hw, originalCobleNativeRightResidual_not_mem K k w⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
