import EPIActualNativePulledProductSameInsertionSmallFrameValue
import EPIActualNativeTopSquareModuleSection
/-! Literal local native frames in an actual scheme square. A single
scalar measured upstairs on the complete comparison chart is pulled
along the same actual structural map. No global frame section of a
large concrete geometric module is unfolded. -/
noncomputable section
namespace EPI.ActualNativeRegularProductPullback
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
theorem actual_native_square_restricted_frame_value_of_scalar
    {X Y Z D : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (a : Z ⟶ D) (b : D ⟶ X)
    (h : g≫f=a≫b) (M : X.Modules) (N : D.Modules)
    (e : (pullback b).obj M ≅ N)
    (E : (pullback g).obj ((pullback f).obj M) ≅ (pullback a).obj N)
    (hE : E=actualNativeTopSquareModuleIso f g a b h M N e)
    (U : X.Opens) (V : Y.Opens) (T : D.Opens) (R : Z.Opens)
    (hV : V≤f⁻¹ᵁ U) (hT : T≤b⁻¹ᵁ U) (hR : R≤g⁻¹ᵁ V) (hA : R≤a⁻¹ᵁ T)
    (s : O U.toScheme ≅ M.restrict U.ι)
    (t : O T.toScheme ≅ N.restrict T.ι) (r : Γ(D,T))
    (hs : e.hom.app T
      (ambientCompatibleFrameSection ((pullback b).obj M) T
        (restrictedPulledProductFrame b M U T hT s)) = r • ambientCompatibleFrameSection N T t) :
    let P := (pullback f).obj M
    let s₁ := restrictedPulledProductFrame f M U V hV s
    let s₂ := restrictedPulledProductFrame g P V R hR s₁
    let t₂ := restrictedPulledProductFrame a N T R hA t
    E.hom.app R (ambientCompatibleFrameSection ((pullback g).obj P) R s₂) =
      a.appLE T R hA r • ambientCompatibleFrameSection ((pullback a).obj N) R t₂ := by
  let P := (pullback f).obj M
  let Q := (pullback b).obj M
  let s₁ := restrictedPulledProductFrame f M U V hV s
  let s₂ := restrictedPulledProductFrame g P V R hR s₁
  let u₁ := restrictedPulledProductFrame b M U T hT s
  let u₂ := restrictedPulledProductFrame a Q T R hA u₁
  let t₂ := restrictedPulledProductFrame a N T R hA t
  let x := ambientCompatibleFrameSection M U s
  let E₁ := (pullbackComp g f).app M
  let E₂ := (pullbackCongr h).app M
  let E₃ := (pullbackComp a b).app M
  let F := pullback a
  let h₁ : R ≤ (g≫f)⁻¹ᵁ U := hR.trans (g.preimage_mono hV)
  let h₂ : R ≤ (a≫b)⁻¹ᵁ U := hA.trans (a.preimage_mono hT)
  let z₁ := actualNativePullSectionLE (g≫f) M U R h₁ x
  let z₂ := actualNativePullSectionLE (a≫b) M U R h₂ x
  have ha : ambientCompatibleFrameSection ((pullback g).obj P) R s₂ = E₁.inv.app R z₁ :=
    (actual_native_restricted_pulled_frame_value g P V R hR s₁).trans
      ((congrArg (actualNativePullSectionLE g P V R hR)
        (actual_native_restricted_pulled_frame_value f M U V hV s)).trans
          (actual_native_pull_section_LE_comp f g M U V R hV hR x).symm)
  have hb : E₁.hom.app R (E₁.inv.app R z₁) = z₁ :=
    congrArg (fun m : (pullback (g≫f)).obj M ⟶ (pullback (g≫f)).obj M => m.app R z₁) E₁.inv_hom_id
  have hc : E₂.hom.app R z₁ = z₂ := actual_native_pull_section_LE_congr h M U R h₁ h₂ x
  have hd : E₃.inv.app R z₂ = ambientCompatibleFrameSection ((pullback a).obj Q) R u₂ :=
    (actual_native_pull_section_LE_comp b a M U T R hT hA x).trans
      ((congrArg (actualNativePullSectionLE a Q T R hA)
        (actual_native_restricted_pulled_frame_value b M U T hT s).symm).trans
          (actual_native_restricted_pulled_frame_value a Q T R hA u₁).symm)
  have he : (F.map e.hom).app R (ambientCompatibleFrameSection ((pullback a).obj Q) R u₂) =
      a.appLE T R hA r • ambientCompatibleFrameSection ((pullback a).obj N) R t₂ :=
    (congrArg ((F.map e.hom).app R).hom
      (actual_native_restricted_pulled_frame_value a Q T R hA u₁)).trans
      ((actual_native_pull_section_LE_map a e.hom T R hA
        (ambientCompatibleFrameSection Q T u₁)).trans
        ((congrArg (actualNativePullSectionLE a N T R hA) hs).trans
          ((actual_native_pull_section_LE_smul a N T R hA r (ambientCompatibleFrameSection N T t)).trans
            (congrArg (a.appLE T R hA r • ·)
              (actual_native_restricted_pulled_frame_value a N T R hA t).symm))))
  rw [hE]
  change (F.map e.hom).app R (E₃.inv.app R (E₂.hom.app R (E₁.hom.app R
    (ambientCompatibleFrameSection ((pullback g).obj P) R s₂)))) = _
  exact (congrArg ((F.map e.hom).app R).hom
    ((congrArg (E₃.inv.app R).hom ((congrArg (E₂.hom.app R).hom
      ((congrArg (E₁.hom.app R).hom ha).trans hb)).trans hc)).trans hd)).trans he
end EPI.ActualNativeRegularProductPullback
