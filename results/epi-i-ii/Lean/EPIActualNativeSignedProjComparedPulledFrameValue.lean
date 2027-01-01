import EPIActualClosedBoundaryCoordinateReadback
import EPIActualNativeSignedProjPulledFrameValue

/-! Transport the known literal signed pulled generator through the
given original comparison of modules. In particular this is the same
native old J source iso already used by the original W source. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualNativePullbackSections
open EPI.ActualPullbackOpenFrame EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualSignedProjPulledFrames
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem ambient_section_map_of_frame {X : Scheme.{u}} {M N : X.Modules}
    (V : X.Opens) (m : M ≅ N) (e : O V.toScheme ≅ M.restrict V.ι) :
    ambientCompatibleFrameSection N V (e ≪≫ (restrictFunctor V.ι).mapIso m) =
      m.hom.app V (ambientCompatibleFrameSection M V e) := by
  let s := (M.restrict V.ι).unitHomEquivTop e.hom
  exact EPI.ActualClosedBoundary.nativeOpenTopLinearEquiv_natural m.hom V s

set_option maxRecDepth 1400 in
theorem actual_signed_Proj_compared_pulled_frame_ambient_section_on_subopen {X : Scheme.{u}}
    (p : X ⟶ Proj G) (n : ℤ) (M : X.Modules)
    (e : M ≅ (pullback p).obj (Proj.twistingSheaf G n)) {f : A} (hf : f ∈ G 1)
    (U : (Proj G).Opens) (hU : U ≤ Proj.basicOpen G f)
    (V : X.Opens) (hV : V ≤ p ⁻¹ᵁ U) :
    let L : (Proj G).Modules := Proj.twistingSheaf G n
    let F := actualSignedProjPulledFrame G p M n e hf U hU
    ambientCompatibleFrameSection M V (restrictNativeFrame M (homOfLE hV) F) =
      e.inv.app V (actualNativePullSectionLE p L U V hV
        (Proj.twistingSheaf.epiThinChartGenerator n f hf U hU)) := by
  let L : (Proj G).Modules := Proj.twistingSheaf G n
  let P := (pullback p).obj L
  let W := p ⁻¹ᵁ U
  let fU : O W.toScheme ≅ P.restrict W.ι :=
    pullbackOpenFrame p U L (EPI.ProjSignedHomogeneousShift.signedNativeChartFrame G hf U hU n)
  let F₀ : O W.toScheme ≅ P.restrict W.ι := actualSignedProjPulledFrame G p P n (Iso.refl _) hf U hU
  let F : O W.toScheme ≅ M.restrict W.ι := actualSignedProjPulledFrame G p M n e hf U hU
  let s : Γ(P,W) := ambientCompatibleFrameSection P W F₀
  let j : V ⟶ W := homOfLE hV
  have hF₀ : F₀ = fU := by
    apply Iso.ext
    change fU.hom ≫ (restrictFunctor W.ι).map (𝟙 P) = fU.hom
    have hm : (restrictFunctor W.ι).map (𝟙 P) = 𝟙 (P.restrict W.ι) :=
      (restrictFunctor W.ι).map_id P
    exact (congrArg (fun k : P.restrict W.ι ⟶ P.restrict W.ι => fU.hom ≫ k) hm).trans
      (Category.comp_id _)
  have hF : F = F₀ ≪≫ (restrictFunctor W.ι).mapIso e.symm :=
    congrArg (fun z : O W.toScheme ≅ P.restrict W.ι => z ≪≫ (restrictFunctor W.ι).mapIso e.symm) hF₀.symm
  have hA : ambientCompatibleFrameSection M W F = e.inv.app W s :=
    (congrArg (ambientCompatibleFrameSection M W) hF).trans
      (ambient_section_map_of_frame W e.symm F₀)
  have hM : ambientCompatibleFrameSection M V (restrictNativeFrame M j F) =
      M.presheaf.map j.op (ambientCompatibleFrameSection M W F) :=
    (congrArg (ambientCompatibleFrameSection M V)
      (over_site_and_direct_native_subopen_frame_eq hV M F)).trans
        (native_direct_subopen_frame_ambient_section M hV F)
  have hP : P.presheaf.map j.op s =
      ambientCompatibleFrameSection P V (restrictNativeFrame P j F₀) :=
    ((congrArg (ambientCompatibleFrameSection P V)
      (over_site_and_direct_native_subopen_frame_eq hV P F₀)).trans
        (native_direct_subopen_frame_ambient_section P hV F₀)).symm
  have hNat : M.presheaf.map j.op (e.inv.app W s) = e.inv.app V (P.presheaf.map j.op s) :=
    (ConcreteCategory.congr_hom (e.inv.mapPresheaf.naturality j.op) s).symm
  have hValue := actual_signed_Proj_pulled_frame_ambient_section_on_subopen G p n hf U hU V hV
  exact hM.trans ((congrArg (M.presheaf.map j.op).hom hA).trans
    (hNat.trans (congrArg (e.inv.app V).hom (hP.trans hValue))))

end EPI.ActualSignedProjPulledFrames
