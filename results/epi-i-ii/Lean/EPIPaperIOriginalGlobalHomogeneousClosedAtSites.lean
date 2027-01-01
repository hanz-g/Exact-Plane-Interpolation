import EPIPaperIOriginalX0FixedDegreeAtSites
import EPIPaperIOriginalX0PulledHomogeneous

/-! Compare the genuine global closed unit on the original fixed-degree
homogeneous section with the same weighted atSites. The forward direction
has an explicit, local faithfulness premise on the actual closed frame. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalGlobalHomogeneousClosedAtSites

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
open EPIPaperI.ActualPlaneFixedDegreeSection
open EPIPaperI.OriginalChartZeroAffineReesConsumer
open EPIPaperI.OriginalX0FixedDegreeAtSites
open EPIPaperI.OriginalX0PulledSectionNaturality

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData)

abbrev closedOpen := J.subschemeι ⁻¹ᵁ chartPreimage π
abbrev closedTwist (D : ℕ) := (pullback J.subschemeι).obj (pulledTwist π D)

abbrev closedUnit (D : ℕ) :
    pulledTwist π D ⟶ (pushforward J.subschemeι).obj (closedTwist π J D) :=
  (pullbackPushforwardAdjunction J.subschemeι).unit.app (pulledTwist π D)

/-- The actual adjunction image of the same pulled (X₀^D) frame section.
Its codomain is the genuine closed pullback on the actual open (i^{-1}W). -/
def closedFrameValue (D : ℕ) :
    Γ(closedTwist π J D, closedOpen π J) :=
  (closedUnit π J D).app (chartPreimage π) (pulledX₀Frame π D)

/-- A sufficient exact provider for canceling the closed frame. This is a
linear coordinate over the actual section ring, sending the actual closed
image of the frame to 1. It is not supplied by a ring isomorphism alone. -/
theorem closedFrame_faithful_of_coordinate (D : ℕ)
    (ell : Γ(closedTwist π J D, closedOpen π J) →ₗ[Γ(J.subscheme, closedOpen π J)]
      Γ(J.subscheme, closedOpen π J))
    (hEll : ell (closedFrameValue π J D) = 1) :
    Function.Injective (fun a : Γ(J.subscheme, closedOpen π J) => a • closedFrameValue π J D) := by
  intro a b hab
  let w : Γ(closedTwist π J D, closedOpen π J) := closedFrameValue π J D
  change a • w = b • w at hab
  have h : ell (a • w) = ell (b • w) :=
    congrArg (fun z : Γ(closedTwist π J D, closedOpen π J) => ell z) hab
  have ha : ell (a • w) = a • ell w := ell.map_smul a w
  have hb : ell (b • w) = b • ell w := ell.map_smul b w
  have hw : ell w = 1 := hEll
  rw [ha, hb, hw] at h
  change a * 1 = b * 1 at h
  exact (mul_one a).symm.trans (h.trans (mul_one b))

/-- The unchanged fixed-degree section, constructed from precisely the
original P_c, and pulled back along the given native π. -/
def pulledFixedDegreeSection (D : ℕ) (c : BiranII.Lower K (D + 1)) :
    Γ(pulledTwist π D, (⊤ : Y.Opens)) :=
  pullAtTop π D
    (sectionFromBounded K D (EPI.PolynomialJet.polynomial K (D + 1) c)
      (EPI.PolynomialJet.polynomial_degree c))

private def closedCoefficient (D : ℕ) (c : BiranII.Lower K (D + 1)) :
    Γ(J.subscheme, closedOpen π J) :=
  (J.subschemeι.app (chartPreimage π)).hom
    ((π.app (originalOpen K)).hom (fixedDegreeCoefficient K D c))

/-- The actual local closed restriction is multiplication of the exact
original closed coefficient by the same closed-frame value. -/
theorem closedUnit_fixedDegree_on_chart (D : ℕ) (c : BiranII.Lower K (D + 1)) :
    (show Γ(closedTwist π J D, closedOpen π J) from
      (closedUnit π J D).app (chartPreimage π)
        ((pulledTwist π D).presheaf.map
          (homOfLE (show chartPreimage π ≤ (⊤ : Y.Opens) from le_top)).op
          (pulledFixedDegreeSection π D c))) =
    (J.subschemeι.app (chartPreimage π)).hom
      ((π.app (originalOpen K)).hom (fixedDegreeCoefficient K D c)) • closedFrameValue π J D := by
  let W := chartPreimage π
  let M := pulledTwist π D
  let P := EPI.PolynomialJet.polynomial K (D + 1) c
  let F := fixedHomogenization K D P
  let hF : F ∈ grade K D :=
    fixedHomogenization_mem K D P (EPI.PolynomialJet.polynomial_degree c)
  let a := (π.app (originalOpen K)).hom (fixedDegreeCoefficient K D c)
  let q := closedUnit π J D
  have hr :
      M.presheaf.map (homOfLE (show W ≤ (⊤ : Y.Opens) from le_top)).op
          (pulledFixedDegreeSection π D c) = a • pulledX₀Frame π D :=
    pulledHomogeneous_restrict_eq_frame π D F hF
  have h₁ := congrArg (fun t : Γ(M, W) => q.app W t) hr
  have h₂ := q.app_smul a (pulledX₀Frame π D)
  exact h₁.trans h₂

variable {ι : Type*} [Fintype ι]

/-- Exact conditional global iff for the proposed fixed-degree sections.
The forward implication cancels a scalar against the genuine closed frame.
The reverse is the already checked support/naturality implication. -/
theorem original_global_closedUnit_zero_iff_atSites
    (p : ι → K × K) (n : ι → ℕ)
    (e : (preimage₀ π).toScheme ≅ affineRees p)
    (hπ : (affineIntoOriginal π p e) ≫ π = affineπ p ≫ parameterization K)
    (hI : IdealImageCompatibility π p e n J) (hp : Function.Injective p)
    (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y))
    (D : ℕ) (c : BiranII.Lower K (D + 1))
    (hFaithful : Function.Injective
      (fun a : Γ(J.subscheme, closedOpen π J) => a • closedFrameValue π J D)) :
    (closedUnit π J D).app (⊤ : Y.Opens) (pulledFixedDegreeSection π D c) = 0 ↔
      BiranII.atSites n p (D + 1) c = 0 := by
  let W := chartPreimage π
  let M := pulledTwist π D
  let t := pulledFixedDegreeSection π D c
  let q := closedUnit π J D
  let w : Γ(closedTwist π J D, closedOpen π J) := closedFrameValue π J D
  let a := closedCoefficient π J D c
  have hf : a • w = 0 ↔ a = 0 :=
    ⟨fun h => hFaithful (h.trans (zero_smul _ w).symm), fun h => h ▸ zero_smul _ w⟩
  exact (EPI.SchemeClosedSupportGamma.closedUnit_app_top_eq_zero_iff J M W hW t).trans
    ((iff_of_eq (congrArg (fun z => z = 0) (closedUnit_fixedDegree_on_chart π J D c))).trans
      (hf.trans (same_original_closed_coefficient_zero_iff_atSites K π p n e J hπ hI hp D c)))

end
end EPIPaperI.OriginalGlobalHomogeneousClosedAtSites
