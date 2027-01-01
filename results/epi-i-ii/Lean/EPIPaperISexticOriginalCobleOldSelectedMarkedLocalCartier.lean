import EPIPaperISexticOriginalCobleOldSelectedCutEquiv
import EPIPaperISexticOriginalCobleOldSeparatorResidualFromNativeFactor
import EPIPaperISexticOriginalCobleOldSeparatorResidualGlue
import EPIPaperISexticOriginalCobleNativeResidualData
import EPIPaperISexticOriginalCobleNativeSeparatorNonmem

/-! Assemble the same chosen original separator cut, native residual
and actual section equivalence, without a residual hypothesis. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero
open EPIOneMarkedRees EPIOneMarkedRees.Overlap EPIOneMarkedRees.IdealSections.Principal
open scoped AlgebraicGeometry

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (i : Fin 10) (j : Fin 2) (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K)

private abbrev p := originalCobleAffineOrderedMark K i
private abbrev W := originalCobleOldSeparatorAffineOpen K t s
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev S := OriginalCobleOldSelectedCutRing K t s
private abbrev uCut := originalCobleOldSelectedCutException K t s
private abbrev fCut := originalCobleOldSelectedCutSextic K t s
private abbrev q := originalCobleOldSeparatorSectionsEquiv K t s

theorem originalCobleOldSelectedMarked_local_Cartier
    (hs : s ≠ 0) (ht : t.val = s * markedGenerator (p K i) j)
    (hI : (OriginalCobleOldCoordinateCenter K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
      (markedIdeal (p K i)).map (algebraMap (Poly₂ K) (Localization.Away s)))
    (hKeep : IsCoprime (markedIdeal (p K i)) (Ideal.span (Set.singleton s))) :
    ∃ gCut : S K t s,
      (Ideal.span (Set.singleton (uCut K t s))).IsPrime ∧
      gCut ∉ Ideal.span (Set.singleton (uCut K t s)) ∧
      fCut K t s = (uCut K t s)^2*gCut ∧
      ∃ u₀ g₀ F₀ : Γ(Y K,(W K t s).val),
        IsRegular u₀ ∧ IsRegular g₀ ∧
        (originalCobleOldExceptionalIdeal K).ideal (W K t s) = Ideal.span (Set.singleton u₀) ∧
        (originalCobleStrictTransformIdeal K).ideal (W K t s) = Ideal.span (Set.singleton g₀) ∧
        ((literalSexticOriginalQuotientToPlane K).ker.comap
          (originalCobleGluedOldProjection K)).ideal (W K t s) = Ideal.span (Set.singleton F₀) ∧
        F₀ = u₀^2*g₀ ∧
        q K t s u₀ = uCut K t s ∧ q K t s g₀ = gCut ∧ q K t s F₀ = fCut K t s := by
  let e : S K t s ≃+* OriginalCobleOneMarkCutRing K i j s :=
    originalCobleOldSelectedCutEquiv K i j t s hs ht hI
  have he (x : Poly₂ K) :
      e (originalCobleOldSelectedCutMap K t s
        (algebraMap (Poly₂ K) (OriginalCobleOldReesChartRing K t) x)) =
      originalCobleOneMarkCutCoeff K i j s x :=
    originalCobleOldSelectedCutEquiv_coeff K i j t s hs ht hI x
  have hSep := originalCobleNativeSeparator_not_mem_exception (p K i) j s hKeep
  obtain ⟨G,hF,hG⟩ := originalCobleNativeResidual_data K i j
  obtain ⟨hp,g,hg,hfg⟩ :=
    originalCobleOldSelectedCut_residual_of_native_factor K i j t s e G ht he hF hSep hG
  exact ⟨g,hp,hg,hfg,originalCobleOldSeparator_actual_local_Cartier_data K t s hs g hp hg hfg⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
