import EPIPaperISexticOriginalCobleOldReesTrueResidualFrame
import EPIPaperISexticOriginalCobleConductorReesChart

/-! Bind the literal native radius to its coefficient in SrcA, first
in the pinned chart ring, then through actual ΓSpecIso. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))
variable (hn : originalCobleAffineNormalizationFromPlane K t.val ≠ 0)
variable (hp : (OriginalCobleOldCoordinateCenter K).map (originalCobleAffineNormalizationFromPlane K) =
  Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K t.val)))

private abbrev B := actualReesChart (OriginalCobleOldCoordinateCenter K) t
private abbrev R := CommRingCat.of (B K t)
private abbrev F := originalCobleAffineNormalizationFromPlane K

theorem originalCobleOldReesGammaCoeff_radius_on_ring :
    let φ : B K t →+* SrcA K := originalCobleConductorReesChartRingHom K t hn hp
    φ (algebraMap (Poly₂ K) (B K t) t.val) = F K t.val := by
  let φ : B K t →+* SrcA K := originalCobleConductorReesChartRingHom K t hn hp
  let j : Poly₂ K →+* B K t := algebraMap (Poly₂ K) (B K t)
  have hc : φ.comp j = F K := originalCobleConductorReesChartRingHom_coeff K t hn hp
  exact congrArg (fun v : Poly₂ K →+* SrcA K => v t.val) hc

theorem originalCobleOldReesGammaCoeff_native_radius :
    let φ : B K t →+* SrcA K := originalCobleConductorReesChartRingHom K t hn hp
    let e : Γ(Spec (R K t),⊤) ≅ R K t := Scheme.ΓSpecIso (R K t)
    φ (e.hom (originalCobleOldNativeFrameRadius K t)) = F K t.val := by
  let φ : B K t →+* SrcA K := originalCobleConductorReesChartRingHom K t hn hp
  let e : Γ(Spec (R K t),⊤) ≅ R K t := Scheme.ΓSpecIso (R K t)
  let w : B K t := algebraMap (Poly₂ K) (B K t) t.val
  change φ (e.hom (e.inv w)) = F K t.val
  have h : e.hom (e.inv w) = w := e.inv_hom_id_apply w
  exact (congrArg (fun v : B K t => φ v) h).trans
    (originalCobleOldReesGammaCoeff_radius_on_ring K t hn hp)

end EPIPaperISexticProj.E0AlgebraicSpecialization
