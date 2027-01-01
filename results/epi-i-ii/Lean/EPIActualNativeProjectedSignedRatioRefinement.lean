import EPIActualNativeComparedSignedFrameOnPhysicalOpen

/-! Restrict the literal projected signed ratio on the true source
and refine the actual base overlap. The ratio is the same unit,
rather than a newly chosen invertible section. -/
noncomputable section
namespace EPI.ActualSignedProjPulledFrames
open AlgebraicGeometry CategoryTheory Opposite
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]
variable {X : Scheme.{u}}

theorem native_projected_signed_ratio_top_restrict
    (p : X ⟶ Proj G) {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g)
    (V T : X.Opens) (hV : V ≤ p ⁻¹ᵁ U) (l : T ≤ V) :
    Units.map ((X.homOfLE l).appTop.hom.toMonoidHom)
      (nativeProjectedSignedRatioAtTop G p hf hg U hF hG V hV) =
      nativeProjectedSignedRatioAtTop G p hf hg U hF hG T (l.trans hV) := by
  let z : Γ(Proj G,U) := (↑(signedOrderedRatioUnit G hf hg U hF hG) : Γ(Proj G,U))
  apply Units.ext
  change (X.homOfLE l).appTop (V.topIso.inv (p.appLE U V hV z)) =
    T.topIso.inv (p.appLE U T (l.trans hV) z)
  exact (Scheme.homOfLE_appTop_topIso_inv l (p.appLE U V hV z)).trans
    (congrArg T.topIso.inv.hom (ConcreteCategory.congr_hom (p.appLE_map hV (homOfLE l).op) z))

private theorem signed_ordered_ratio_unit_coe_restrict
    {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U V : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g)
    (l : V ≤ U) :
    (Proj G).presheaf.map (homOfLE l).op
      (↑(signedOrderedRatioUnit G hf hg U hF hG) : Γ(Proj G,U)) =
      (↑(signedOrderedRatioUnit G hf hg V (l.trans hF) (l.trans hG)) : Γ(Proj G,V)) := by
  let a := Proj.awayToSection G f
    (HomogeneousLocalization.Away.mk G hf 1 g (by simpa only [one_nsmul] using hg))
  change (Proj G).presheaf.map (homOfLE l).op
    ((Proj G).presheaf.map (homOfLE hF).op a) =
      (Proj G).presheaf.map (homOfLE (l.trans hF)).op a
  have h : (homOfLE hF).op ≫ (homOfLE l).op = (homOfLE (l.trans hF)).op :=
    Subsingleton.elim _ _
  exact (ConcreteCategory.congr_hom ((Proj G).presheaf.map_comp (homOfLE hF).op
    (homOfLE l).op).symm a).trans
      (congrArg (fun k => (Proj G).presheaf.map k a) h)

theorem native_projected_signed_ratio_top_base_refine
    (p : X ⟶ Proj G) {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U V : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g)
    (l : V ≤ U) (T : X.Opens) (hT : T ≤ p ⁻¹ᵁ V) :
    nativeProjectedSignedRatioAtTop G p hf hg U hF hG T (hT.trans (p.preimage_mono l)) =
      nativeProjectedSignedRatioAtTop G p hf hg V (l.trans hF) (l.trans hG) T hT := by
  let z : Γ(Proj G,U) := (↑(signedOrderedRatioUnit G hf hg U hF hG) : Γ(Proj G,U))
  let z' : Γ(Proj G,V) :=
    (↑(signedOrderedRatioUnit G hf hg V (l.trans hF) (l.trans hG)) : Γ(Proj G,V))
  have hz : (Proj G).presheaf.map (homOfLE l).op z = z' :=
    signed_ordered_ratio_unit_coe_restrict G hf hg U V hF hG l
  apply Units.ext
  change T.topIso.inv (p.appLE U T (hT.trans (p.preimage_mono l)) z) =
    T.topIso.inv (p.appLE V T hT z')
  exact congrArg T.topIso.inv.hom
    ((ConcreteCategory.congr_hom (p.map_appLE hT (homOfLE l).op) z).symm.trans
      (congrArg (p.appLE V T hT).hom hz))

end EPI.ActualSignedProjPulledFrames
