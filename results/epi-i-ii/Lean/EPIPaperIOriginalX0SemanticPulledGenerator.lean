import EPIPaperIOriginalX0SemanticPulledTopInverse

/-! The literal original homogeneous X₀ power pulled by pullAtTop and restricted to W. -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0SemanticPulledGenerator

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
open EPIPaperI.OriginalX0BaseFrameModule
open EPIPaperI.OriginalX0PulledFrameIso EPIPaperI.OriginalX0PulledFrameMate
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalBaseAdjunctFrameValue
open EPI.SchemeActualOpenSelfUnitTop

universe u
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K)

/-- Make explicit that the same frame is the restriction of the global
native homogeneous section with numerator X₀ᴰ pulled by pullAtTop. -/
theorem actualPulledFrame_inv_top_eq_pullAtTop (D : ℕ)
    (hD : (planeX₀ K) ^ D ∈ grade K D) :
    (actualPulledX₀FrameIso π D).inv.app (⊤ : (W π).toScheme.Opens)
      (1 : Γ((W π).toScheme, ⊤)) =
    sectionOnOpenTop (W π) (pulledTwist π D)
      ((pulledTwist π D).presheaf.map (homOfLE (show W π ≤ (⊤ : Y.Opens) from le_top)).op
        (pullAtTop π D (Proj.toTwistingSheaf (grade K)
          (rfl : (D : ℤ) = (D : ℤ)) ⊤ ⟨(planeX₀ K) ^ D, hD⟩))) := by
  let j : originalOpen K ⟶ (⊤ : (originalPlane K).Opens) := homOfLE le_top
  let P := Proj.toTwistingSheaf (grade K) (rfl : (D : ℤ) = (D : ℤ)) ⊤ ⟨(planeX₀ K) ^ D, hD⟩
  have hP : (planeL (K := K) D).presheaf.map j.op P = x₀Frame K D :=
    Proj.res_toTwistingSheaf (𝒜 := grade K) (rfl : (D : ℤ) = (D : ℤ)) j ⟨(planeX₀ K) ^ D, hD⟩
  have hn := (pullAtTop_restrict₀ π D P).trans (congrArg (pullAt π D (originalOpen K)) hP)
  exact (actualPulledFrame_inv_top_one π D).trans
    (congrArg (sectionOnOpenTop (W π) (pulledTwist π D)) hn.symm)

end
end EPIPaperI.OriginalX0SemanticPulledGenerator
