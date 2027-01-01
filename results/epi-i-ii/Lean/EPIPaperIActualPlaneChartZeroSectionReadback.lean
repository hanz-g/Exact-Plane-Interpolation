import EPIPaperIActualPlaneChartZeroNativeScheme
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Pullback of true structure sections on the original D₊(X₀) along the
actual affine parameterization, before any twist or blow-up comparison. -/
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem preimage_originalOpen :
    (parameterization K) ⁻¹ᵁ originalOpen K = ⊤ := by
  have hTop :
      (Proj.awayι (grade K) (planeX₀ K) (planeX₀_degree K) Nat.zero_lt_one) ⁻¹ᵁ
        originalOpen K = ⊤ :=
    top_unique (Proj.top_le_awayι_preimage_basicOpen (𝒜 := grade K)
      (planeX₀_degree K) Nat.zero_lt_one)
  change (affineToAway K) ⁻¹ᵁ
    ((Proj.awayι (grade K) (planeX₀ K) (planeX₀_degree K) Nat.zero_lt_one) ⁻¹ᵁ
      originalOpen K) = ⊤
  exact (congrArg (fun V : (Spec (CommRingCat.of (chartRing K))).Opens =>
    (affineToAway K) ⁻¹ᵁ V) hTop).trans (Scheme.Hom.preimage_top (affineToAway K))

theorem top_le_preimage_originalOpen :
    ⊤ ≤ (parameterization K) ⁻¹ᵁ originalOpen K :=
  (preimage_originalOpen K).ge

/-- The actual pullback of a section read from the native degree-zero chart
ring is the actual dehomogenized polynomial, via the canonical Γ-Spec iso. -/
theorem parameterization_appLE_awayToSection (a : chartRing K) :
    ((parameterization K).appLE (originalOpen K) ⊤ (top_le_preimage_originalOpen K)).hom
        ((Proj.awayToSection (grade K) (planeX₀ K)).hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom (dehomogenize K a) := by
  have hChart :
      ((parameterization K).appLE (originalOpen K) ⊤ (top_le_preimage_originalOpen K)).hom
          ((Proj.awayToSection (grade K) (planeX₀ K)).hom a) =
        ((Scheme.ΓSpecIso (CommRingCat.of (chartRing K))).inv ≫ (affineToAway K).appTop).hom a :=
    Proj.comp_awayι_appLE_awayToSection (𝒜 := grade K) (planeX₀_degree K)
      Nat.zero_lt_one (affineToAway K) (top_le_preimage_originalOpen K) a
  have hNatural :
      (Scheme.ΓSpecIso (CommRingCat.of (chartRing K))).inv ≫ (affineToAway K).appTop =
        CommRingCat.ofHom (dehomogenize K) ≫ (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv :=
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (dehomogenize K))).symm
  have hValue :
      ((Scheme.ΓSpecIso (CommRingCat.of (chartRing K))).inv ≫ (affineToAway K).appTop).hom a =
        (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom (dehomogenize K a) :=
    congrArg (fun f : CommRingCat.of (chartRing K) ⟶ Γ(affinePlane K, ⊤) => f.hom a) hNatural
  exact hChart.trans hValue

theorem parameterization_appLE_coordinateRatio (i : Fin 2) :
    ((parameterization K).appLE (originalOpen K) ⊤ (top_le_preimage_originalOpen K)).hom
        ((Proj.awayToSection (grade K) (planeX₀ K)).hom (coordinateRatio K i)) =
      (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom (MvPolynomial.X i) :=
  (parameterization_appLE_awayToSection K (coordinateRatio K i)).trans
    (congrArg (fun a : Poly₂ K => (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom a)
      (dehomogenize_coordinateRatio K i))

end
end EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback
