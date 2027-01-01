import EPIPaperIScalarAlongFiberEquivalence
import EPIPaperIScalarFunctionalRatio
import EPIPaperIScalarPulledFrameProduct

/-! A linear functional on one tensor factor multiplies the observed coefficient -/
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
variable {f' : LineFrame F U}
    (z : (pullback q).obj F ⟶ 𝟙_ Y.Modules)
    (v : (pullback q).obj (M ⊗ F) ≅ (pullback q).obj N)
open Functor.LaxMonoidal

theorem Along.evaluate_at
    (e : μ (pullback q) M F ≫ v.hom = evaluate i.hom z)
    (h : Along q p i f g r) (u : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U)) :
    Along q p v (together f f') g
      (r * observed p u z (f'.onPreimage q).section₀) := by
  obtain ⟨_,a,h,rfl⟩ := h
  let b : Γ(Y,q ⁻¹ᵁ U) := z.app _ (f'.onPreimage q).section₀
  refine ⟨u,a*b,?_,map_mul (evalTrait p u) a b⟩
  have t : v.hom = (Functor.Monoidal.μIso (pullback q) M F).inv ≫ evaluate i.hom z := by
    rw [← e]
    exact ((Functor.Monoidal.μIso (pullback q) M F).inv_hom_id_assoc v.hom).symm
  rw [t]
  change (evaluate i.hom z).app _ ((Functor.Monoidal.μIso (pullback q) M F).inv.app _
    (q.pullbackSections (M ⊗ F) U (together f f').section₀)) = _
  rw [split_tensor]
  change (ρ_ ((pullback q).obj N)).hom.app _ ((i.hom ⊗ₘ z).app _ _) = _
  rw [tensor_sections,h]
  refine (rightUnitor_hom_app_tmulRight ((pullback q).obj N) (U:=q ⁻¹ᵁ U) b
    (a • q.pullbackSections N U g.section₀)).trans ?_
  rw [← mul_smul,mul_comm]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
