import EPIActualNativeSignedProjComparedPulledFrameValue
import EPIActualNativeSignedModelFactorOverlap

/-! The native compared signed line, on a genuine smaller open of the
actual base pullback, has the literal projected ordered ratio as its
transition. This is for the same compared module, not the model line. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualNativePullbackSections
open EPI.ActualNativeFrameCoefficient EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualSignedProjPulledFrames
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]
variable {X : Scheme.{u}}
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

abbrev nativeComparedSignedFrameOnPhysicalOpen (p : X ⟶ Proj G) (M : X.Modules) (n : ℤ)
    (e : M ≅ (pullback p).obj (Proj.twistingSheaf G n)) {f : A} (hf : f ∈ G 1)
    (T : X.Opens) (hT : T ≤ p ⁻¹ᵁ Proj.basicOpen G f) :=
  restrictNativeFrame M (homOfLE hT)
    (actualSignedProjPulledFrame G p M n e hf (Proj.basicOpen G f) le_rfl)

def nativeProjectedSignedRatioAtTop (p : X ⟶ Proj G)
    {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g)
    (T : X.Opens) (hT : T ≤ p ⁻¹ᵁ U) : (Γ(T.toScheme,⊤))ˣ :=
  Units.map T.topIso.inv.hom.toMonoidHom (nativeProjectedSignedRatioUnit G p hf hg U hF hG T hT)

theorem actual_native_compared_signed_frame_on_physical_open_transition
    (p : X ⟶ Proj G) (M : X.Modules) (n : ℤ)
    (e : M ≅ (pullback p).obj (Proj.twistingSheaf G n))
    {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g)
    (T : X.Opens) (hT : T ≤ p ⁻¹ᵁ U) :
    (nativeComparedSignedFrameOnPhysicalOpen G p M n e hg T
      (hT.trans (p.preimage_mono hG))).hom =
    (O T.toScheme).globalSectionsSmul
      (↑(nativeProjectedSignedRatioAtTop G p hf hg U hF hG T hT ^ n) : Γ(T.toScheme,⊤)) ≫
    (nativeComparedSignedFrameOnPhysicalOpen G p M n e hf T
      (hT.trans (p.preimage_mono hF))).hom := by
  let L := Proj.twistingSheaf G n
  let h₀ := hT.trans (p.preimage_mono hF)
  let h₁ := hT.trans (p.preimage_mono hG)
  let F₀ := nativeComparedSignedFrameOnPhysicalOpen G p M n e hf T h₀
  let F₁ := nativeComparedSignedFrameOnPhysicalOpen G p M n e hg T h₁
  let r := nativeProjectedSignedRatioUnit G p hf hg U hF hG T hT
  let c : Γ(X,T) := ↑(r^n)
  let y := nativeProjectedSignedRatioAtTop G p hf hg U hF hG T hT
  let s : Γ((pullback p).obj L,T) :=
    actualNativePullSectionLE p L (Proj.basicOpen G f) T h₀
      (Proj.twistingSheaf.epiThinChartGenerator n f hf (Proj.basicOpen G f) le_rfl)
  have hC : p.appLE U T hT (↑((signedOrderedRatioUnit G hf hg U hF hG)^n) : Γ(Proj G,U)) = c :=
    congrArg (fun z : (Γ(X,T))ˣ => (↑z : Γ(X,T)))
      (map_zpow (Units.map (p.appLE U T hT).hom.toMonoidHom)
        (signedOrderedRatioUnit G hf hg U hF hG) n)
  have h₀s : ambientCompatibleFrameSection M T F₀ = e.inv.app T s :=
    actual_signed_Proj_compared_pulled_frame_ambient_section_on_subopen G p n M e hf
      (Proj.basicOpen G f) le_rfl T h₀
  have h₁s := actual_signed_Proj_compared_pulled_frame_ambient_section_on_subopen G p n M e hg
      (Proj.basicOpen G g) le_rfl T h₁
  have hP := (actual_native_pull_signed_Proj_generator_LE_ratio G p n hf hg U hF hG T hT).trans
    (congrArg (fun z : Γ(X,T) => z • s) hC)
  have hA : ambientCompatibleFrameSection M T F₁ = c • ambientCompatibleFrameSection M T F₀ :=
    h₁s.trans ((congrArg (e.inv.app T).hom hP).trans
      ((Scheme.Modules.Hom.app_smul e.inv c s).trans (congrArg (c • ·) h₀s.symm)))
  have hTop : T.topIso.inv c = (↑(y^n) : Γ(T.toScheme,⊤)) :=
    congrArg (fun z : (Γ(T.toScheme,⊤))ˣ => (↑z : Γ(T.toScheme,⊤)))
      (map_zpow (Units.map T.topIso.inv.hom.toMonoidHom) r n)
  exact (ambientCompatibleFrameSection_hom M T F₁).symm.trans
    ((congrArg (frameHom M T) hA).trans
      ((frameHom_scalar_coefficient M T _ c).trans
        ((congrArg (fun z => (O T.toScheme).globalSectionsSmul z ≫ frameHom M T
          (ambientCompatibleFrameSection M T F₀)) hTop).trans
          (congrArg ((O T.toScheme).globalSectionsSmul (↑(y^n) : Γ(T.toScheme,⊤)) ≫ ·)
            (ambientCompatibleFrameSection_hom M T F₀)))))

end EPI.ActualSignedProjPulledFrames
