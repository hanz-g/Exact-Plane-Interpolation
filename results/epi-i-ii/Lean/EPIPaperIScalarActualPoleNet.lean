import EPIPaperIScalarFrameOverBaseChange
import EPIPaperIScalarNativePoleFrame

/-! The same isomorphism transports every global section of the relative cubic system and the frame. The two original pole ratios pull back literally. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
open TauCeti.AlgebraicGeometry
open EPI.NativeConormalRatio
variable {Y : Scheme.{u}} (q : X ⟶ Y) (M₀ : InvertibleSheaf Y)
    (z : Γ(M₀.obj,⊤))
    (a : Γ((M₀.objTensorPow 2).obj,⊤)) (d : Γ((M₀.objTensorPow 3).obj,⊤))
variable (i : (pullback q).obj (M₀.objTensorPow 3).obj ≅ (powerLine M 3).obj)

def genericPoleNet : Fin 3 → Γ((powerLine M 3).obj,⊤) :=
  fun j => pullVia q i (poleNet M₀ z a d j)

def genericPoleFrame :
    LineFrame (powerLine M 3).obj (q ⁻¹ᵁ M₀.obj.nonvanishingLocus z) :=
  ((poleChartFrame M₀ z 3 (by decide)).onPreimage q).via i

theorem genericPoleValues :
    let f := genericPoleFrame q M₀ z i
    let v := genericPoleNet q M₀ z a d i
    let W := M₀.obj.nonvanishingLocus z
    f.read (v 0) = 1 ∧ f.read (v 1) = q.app W (native_conormal_power_ratio M₀ z 2 (by decide) a) ∧
      f.read (v 2) = q.app W (native_conormal_power_ratio M₀ z 3 (by decide) d) := by
  obtain ⟨r,s,t⟩ := poleChartValues M₀ z a d
  dsimp only [genericPoleFrame,genericPoleNet]
  rw [LineFrame.via_preimage_read,LineFrame.via_preimage_read,LineFrame.via_preimage_read,r,s,t,map_one]
  exact ⟨rfl,rfl,rfl⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
