import EPIPaperISexticOriginalCobleActualManuscriptNamedRankCore

/-! Independently elaborated exact native eW, pair-row condition, residue
representative, and the two literal rank conclusions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.CobleNamedRankScope
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox EPI.ProductTwistLaurentBounds
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
abbrev NamedIso (d t h : ℕ) :=
  nativeLinearHomModuleSheaf ((AW K).obj (A K t)) ((AW K).obj (B K d)) ≅
    originalCobleWNamedBidegreeLine K (v K) (z K) h (d/6)

abbrev PairCondition (d t h p w : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=d/6+20*h) : Prop :=
  ∀ (m : H K d t) (f : OriginalCobleOldWeightedPolynomialSpace K h (d/6) t),
    f.val = originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t) ((AW K).map m) →
    originalCobleOppositeManuscriptPairRowsLinear K h p t w u₀
      (originalCobleActualInverseWeightedSpaceLinear K h (d/6) p t u₀ ht hN f).val = 0

abbrev Representative (d t : ℕ) (m : H K d t) : WChartRing K :=
  letI := originalCobleExtensionHomModule K (v K) d t
  originalCobleActualExtendingResiduePolynomialLinear K d t (Submodule.Quotient.mk m)

abbrev RepresentativePairCondition (d t h p w : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=d/6+20*h) : Prop :=
  ∀ (m : H K d t) (f : OriginalCobleOldWeightedPolynomialSpace K h (d/6) t),
    f.val = Representative K d t m →
    originalCobleOppositeManuscriptPairRowsLinear K h p t w u₀
      (originalCobleActualInverseWeightedSpaceLinear K h (d/6) p t u₀ ht hN f).val = 0

abbrev QuotientBound (d t h p w : ℕ) (u₀ : ℤ) : Prop :=
  letI := originalCobleExtensionHomModule K (v K) d t
  Module.finrank K (H K d t ⧸ (originalCobleExtensionHomTauLinear K (v K) d t).range) ≤
    Module.finrank K (LinearMap.ker (originalCobleManuscriptConstraintLinear K h p t w u₀))

abbrev Conclusion (d t h p w : ℕ) (u₀ : ℤ) : Prop :=
  letI := originalCobleExtendingGenericFractionModule K (v K) d (d/6) t
  FiniteDimensional (FractionRing (PowerSeries K)) (G K d t) ∧
    Module.finrank (FractionRing (PowerSeries K)) (G K d t) ≤
      Module.finrank K (LinearMap.ker (originalCobleManuscriptConstraintLinear K h p t w u₀))

end EPIPaperISexticProj.E0AlgebraicSpecialization.CobleNamedRankScope
