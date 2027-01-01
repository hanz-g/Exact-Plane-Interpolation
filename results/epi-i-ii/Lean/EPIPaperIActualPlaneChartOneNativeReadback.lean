import EPIPaperIActualPlaneChartOneGradedSwap
import EPIPaperIActualPlaneChartZeroX1Transition
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Applying the transported X₁ evaluation to the actual original projective
chart and its structure sections. No new scheme equivalence is used. -/
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartOne.NativeReadback

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistTransition

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The recognizable native Spec leg from the two coordinate variables. -/
def affineToAway₁ : affinePlane K ⟶ Spec (CommRingCat.of (chartRing₁ K)) :=
  Spec.map (CommRingCat.ofHom (dehomogenize₁ K))

/-- The actual parameterization by (u:1:v) into the original Proj. -/
def parameterization₁ : affinePlane K ⟶ originalPlane K :=
  affineToAway₁ K ≫ Proj.awayι (grade K) (originalX₁ K) (originalX₁_mem K) Nat.zero_lt_one

theorem preimage_originalOpen₁ :
    (parameterization₁ K) ⁻¹ᵁ originalOpen₁ K = ⊤ := by
  have hTop :
      (Proj.awayι (grade K) (originalX₁ K) (originalX₁_mem K) Nat.zero_lt_one) ⁻¹ᵁ
        originalOpen₁ K = ⊤ :=
    top_unique (Proj.top_le_awayι_preimage_basicOpen (𝒜 := grade K) (originalX₁_mem K) Nat.zero_lt_one)
  change (affineToAway₁ K) ⁻¹ᵁ
    ((Proj.awayι (grade K) (originalX₁ K) (originalX₁_mem K) Nat.zero_lt_one) ⁻¹ᵁ
      originalOpen₁ K) = ⊤
  exact (congrArg (fun V : (Spec (CommRingCat.of (chartRing₁ K))).Opens =>
    (affineToAway₁ K) ⁻¹ᵁ V) hTop).trans (Scheme.Hom.preimage_top (affineToAway₁ K))

theorem top_le_preimage_originalOpen₁ : ⊤ ≤ (parameterization₁ K) ⁻¹ᵁ originalOpen₁ K :=
  (preimage_originalOpen₁ K).ge

theorem parameterization₁_appLE_awayToSection (a : chartRing₁ K) :
    ((parameterization₁ K).appLE (originalOpen₁ K) ⊤ (top_le_preimage_originalOpen₁ K)).hom
        ((Proj.awayToSection (grade K) (originalX₁ K)).hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom (dehomogenize₁ K a) := by
  have hChart :
      ((parameterization₁ K).appLE (originalOpen₁ K) ⊤ (top_le_preimage_originalOpen₁ K)).hom
          ((Proj.awayToSection (grade K) (originalX₁ K)).hom a) =
        ((Scheme.ΓSpecIso (CommRingCat.of (chartRing₁ K))).inv ≫ (affineToAway₁ K).appTop).hom a :=
    Proj.comp_awayι_appLE_awayToSection (𝒜 := grade K) (originalX₁_mem K)
      Nat.zero_lt_one (affineToAway₁ K) (top_le_preimage_originalOpen₁ K) a
  have hNatural :
      (Scheme.ΓSpecIso (CommRingCat.of (chartRing₁ K))).inv ≫ (affineToAway₁ K).appTop =
        CommRingCat.ofHom (dehomogenize₁ K) ≫ (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv :=
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (dehomogenize₁ K))).symm
  have hValue :
      ((Scheme.ΓSpecIso (CommRingCat.of (chartRing₁ K))).inv ≫ (affineToAway₁ K).appTop).hom a =
        (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom (dehomogenize₁ K a) :=
    congrArg (fun f : CommRingCat.of (chartRing₁ K) ⟶ Γ(affinePlane K, ⊤) => f.hom a) hNatural
  exact hChart.trans hValue

/-- The actual Γ readback of the original degree-zero fraction F/X₁ᵈ. -/
theorem parameterization₁_appLE_homogeneousFraction (d : ℕ) (F : Poly₃ K) (hF : F ∈ grade K d) :
    ((parameterization₁ K).appLE (originalOpen₁ K) ⊤ (top_le_preimage_originalOpen₁ K)).hom
        ((Proj.awayToSection (grade K) (originalX₁ K)).hom (homogeneousFraction₁ K d F hF)) =
      (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom (evaluation₁ K F) :=
  (parameterization₁_appLE_awayToSection K (homogeneousFraction₁ K d F hF)).trans
    (congrArg (fun a : Poly₂ K => (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom a)
      (dehomogenize₁_homogeneousFraction₁ K d F hF))

end
end EPIPaperI.ActualPlaneChartOne.NativeReadback
