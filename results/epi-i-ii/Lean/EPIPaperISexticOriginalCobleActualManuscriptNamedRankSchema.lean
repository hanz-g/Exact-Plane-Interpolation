import EPIPaperISexticOriginalCobleActualManuscriptNamedRankProps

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
/-! Elaborate the statement separately from checking its proof. -/
def statement : Prop :=
  ∀ (d t h p w : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=d/6+20*h),
    ((h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ)) →
    NamedIso K d t h → PairCondition K d t h p w u₀ ht hN →
    Conclusion K d t h p w u₀

end EPIPaperISexticProj.E0AlgebraicSpecialization.CobleNamedRankScope
