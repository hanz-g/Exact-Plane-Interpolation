import EPIActualNativePullbackFrameAmbientSection
import EPIActualSignedProjPulledFrames
import EPIActualOverSiteDirectSubopenFrame

/-! The signed chart frames already chosen for the actual W model have
the literal pulled signed-generator value on each smaller native open.
The comparison of pulled modules here is the very same identity iso
used in the canonical model, not a change of frame. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame
open EPI.ActualNativePulledFrameUnit EPI.ActualOpenDualFrame
open EPI.ActualNativeLaurentChartReadback EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualSignedProjPulledFrames
universe u v
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem frameHom_section_injective {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    Function.Injective (frameHom M U) := by
  intro a b h
  let Q := M.restrict U.ι
  let j : (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) ⟶ U := homOfLE (U.ι_image_le ⊤)
  have hj : j = eqToHom U.ι_image_top := Subsingleton.elim _ _
  let _ : IsIso j := by rw [hj]; infer_instance
  have hh : restrictedBasisSection M U a = restrictedBasisSection M U b :=
    Q.unitHomEquivTop.symm.injective h
  exact (ConcreteCategory.bijective_of_isIso (M.presheaf.map j.op)).injective
    ((ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.ι ⊤).inv).injective hh)

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

theorem actual_signed_Proj_pulled_frame_ambient_section_on_subopen {X : Scheme.{u}}
    (p : X ⟶ Proj G) (n : ℤ) {f : A} (hf : f ∈ G 1)
    (U : (Proj G).Opens) (hU : U ≤ Proj.basicOpen G f)
    (V : X.Opens) (hV : V ≤ p ⁻¹ᵁ U) :
    let M : (Proj G).Modules := Proj.twistingSheaf G n
    let Q := (pullback p).obj M
    let E := actualSignedProjPulledFrame G p Q n (Iso.refl _) hf U hU
    ambientCompatibleFrameSection Q V (restrictNativeFrame Q (homOfLE hV) E) =
      actualNativePullSectionLE p M U V hV (Proj.twistingSheaf.epiThinChartGenerator n f hf U hU) := by
  let M : (Proj G).Modules := Proj.twistingSheaf G n
  let Q := (pullback p).obj M
  let W := p ⁻¹ᵁ U
  let e : O U.toScheme ≅ M.restrict U.ι := signedNativeChartFrame G hf U hU n
  let E : O W.toScheme ≅ Q.restrict W.ι := actualSignedProjPulledFrame G p Q n (Iso.refl _) hf U hU
  let t := Proj.twistingSheaf.epiThinChartGenerator n f hf U hU
  have he : E = pullbackOpenFrame p U M e := by
    apply Iso.ext
    change (pullbackOpenFrame p U M e).hom ≫ (restrictFunctor W.ι).map (𝟙 Q) = _
    have hm : (restrictFunctor W.ι).map (𝟙 Q) = 𝟙 (Q.restrict W.ι) :=
      (restrictFunctor W.ι).map_id Q
    exact (congrArg (fun k : Q.restrict W.ι ⟶ Q.restrict W.ι =>
      (pullbackOpenFrame p U M e).hom ≫ k) hm).trans (Category.comp_id _)
  have ht : ambientCompatibleFrameSection M U e = t :=
    frameHom_section_injective M U ((ambientCompatibleFrameSection_hom M U e).trans
      (signedNativeChartFrame_hom G hf U hU n))
  have hE : ambientCompatibleFrameSection Q W E = actualNativePullSection p M U t :=
    (congrArg (ambientCompatibleFrameSection Q W) he).trans
      ((actual_pullback_open_frame_ambient_section p U M e).trans
        (congrArg (actualNativePullSection p M U) ht))
  have hV' : ambientCompatibleFrameSection Q V (restrictNativeFrame Q (homOfLE hV) E) =
      Q.presheaf.map (homOfLE hV).op (ambientCompatibleFrameSection Q W E) :=
    (congrArg (ambientCompatibleFrameSection Q V) (over_site_and_direct_native_subopen_frame_eq hV Q E)).trans
      (native_direct_subopen_frame_ambient_section Q hV E)
  exact hV'.trans (congrArg (Q.presheaf.map (homOfLE hV).op).hom hE)

end EPI.ActualSignedProjPulledFrames
