import EPIPaperIScalarAlongTransferredContact

/-! Adjusting a single shared ambient frame by a unit without changing either component map -/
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

open EPI.Incidence.Coble.Copies (SpecOf)
open Branch Lift
variable {K : Type u} [Field K]
    {X Y Z : Scheme.{u}} {M N F G : X.Modules} {U V : X.Opens}
    {q : Y ⟶ X} {p : SpecOf K ⟶ Y}
    {i : (pullback q).obj M ≅ (pullback q).obj N}
    {f : LineFrame M U} {g : LineFrame N U} {r : K}
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {D : TwoEnds K X Y Z} {a b a' b' : Bool → K}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_tensorProduct)
variable {H J : LineBundleClass X}

variable {W : Scheme.{u}}
open BridgeComparison
variable {w : SpecOf K ⟶ X}

def LineFrame.adjust (f : LineFrame M U) (c : Γ(X,U)) (h : IsUnit c) : LineFrame M U where
  section₀ := c • f.section₀
  frame W j := by
    have a : IsUnit (X.presheaf.map j.op c) := h.map _
    have t := (f.frame W j).comp a.unit.mulRight.bijective
    have b : Function.Bijective fun y : Γ(X,W) =>
        (y * X.presheaf.map j.op c) • M.presheaf.map j.op f.section₀ := t
    simp only [Scheme.Modules.map_smul,← mul_smul]
    exact b

theorem Along.adjust (h : Along q p i f g r) {c : Γ(X,U)} (z : IsUnit c)
    (u : ⊤ ≤ (p ≫ q) ⁻¹ᵁ U) :
    Along q p i (f.adjust c z) g (evalTrait (p ≫ q) u c * r) := by
  obtain ⟨u',a,h,rfl⟩ := h
  refine ⟨u',q.app _ c * a,?_,?_⟩
  · rw [LineFrame.adjust]
    dsimp only
    rw [LinearMap.map_smulₛₗ,Scheme.Modules.Hom.app_smul,h,mul_smul]
  · rw [map_mul,trait_comp p q u u']

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
