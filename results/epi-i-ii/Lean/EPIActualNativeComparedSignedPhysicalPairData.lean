import EPIActualNativeComparedSignedFrameOnPhysicalOpen

/-! Package a fixed compared module, two actual chart restrictions and
their already proved literal coefficient. This avoids unfolding a large
original W module when specializing the generic transition. -/
noncomputable section
namespace EPI.ActualSignedProjPulledFrames
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

structure NativeSignedPhysicalPairData {X : Scheme.{u}} (M : X.Modules) (T : X.Opens) (n : ℤ) where
  lowerFrame : O T.toScheme ≅ M.restrict T.ι
  upperFrame : O T.toScheme ≅ M.restrict T.ι
  coordinate : (Γ(T.toScheme,⊤))ˣ
  transition : upperFrame.hom =
    (O T.toScheme).globalSectionsSmul (↑(coordinate^n) : Γ(T.toScheme,⊤)) ≫ lowerFrame.hom

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]
variable {X : Scheme.{u}}

def nativeSignedPhysicalPairData (p : X ⟶ Proj G) (M : X.Modules) (n : ℤ)
    (e : M ≅ (pullback p).obj (Proj.twistingSheaf G n))
    {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g)
    (T : X.Opens) (hT : T ≤ p ⁻¹ᵁ U) : NativeSignedPhysicalPairData M T n :=
  ⟨nativeComparedSignedFrameOnPhysicalOpen G p M n e hf T (hT.trans (p.preimage_mono hF)),
    nativeComparedSignedFrameOnPhysicalOpen G p M n e hg T (hT.trans (p.preimage_mono hG)),
    nativeProjectedSignedRatioAtTop G p hf hg U hF hG T hT,
    actual_native_compared_signed_frame_on_physical_open_transition G p M n e hf hg U hF hG T hT⟩

end EPI.ActualSignedProjPulledFrames
