import EPIActualNativeComparedSignedFrameOnPhysicalOpen

/-! The actual ordered projected unit on a common open has exactly the
native coefficient pulled from the denominator chart's awayToSection.
This is a direct native appLE identity, with no additional affine
factorization or arbitrary choice of unit. -/
noncomputable section
namespace EPI.ActualSignedProjPulledFrames
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]
variable {X : Scheme.{u}}

theorem native_projected_signed_ratio_top_coe_chart_section
    (p : X ⟶ Proj G) {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g)
    (T : X.Opens) (hT : T ≤ p ⁻¹ᵁ U) :
    (↑(nativeProjectedSignedRatioAtTop G p hf hg U hF hG T hT) : Γ(T.toScheme,⊤)) =
      T.topIso.inv (p.appLE (Proj.basicOpen G f) T (hT.trans (p.preimage_mono hF))
        (Proj.awayToSection G f (Away.mk G hf 1 g (by simpa only [one_nsmul] using hg)))) := by
  let z := Proj.awayToSection G f (Away.mk G hf 1 g (by simpa only [one_nsmul] using hg))
  change T.topIso.inv (p.appLE U T hT ((Proj G).presheaf.map (homOfLE hF).op z)) =
    T.topIso.inv (p.appLE (Proj.basicOpen G f) T (hT.trans (p.preimage_mono hF)) z)
  exact congrArg T.topIso.inv.hom (ConcreteCategory.congr_hom (p.map_appLE hT (homOfLE hF).op) z)

end EPI.ActualSignedProjPulledFrames
