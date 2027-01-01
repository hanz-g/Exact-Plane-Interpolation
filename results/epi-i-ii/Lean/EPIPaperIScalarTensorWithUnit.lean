import EPIPaperIScalarPrescribeComponentValue

/-! The old comparison after adjoining a functional invertible on the whole component -/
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
variable (i' : (pullback q).obj M ≅ (pullback q).obj N)

def adjoin [IsIso z] :
    (pullback q).obj (M ⊗ F) ≅ (pullback q).obj N :=
  (Functor.Monoidal.μIso (pullback q) M F).symm ≪≫
    (i' ⊗ᵢ asIso z) ≪≫ ρ_ _

theorem adjoin_evaluate [IsIso z] :
    μ (pullback q) M F ≫ (adjoin z i').hom = evaluate i'.hom z := by
  exact (Functor.Monoidal.μIso (pullback q) M F).hom_inv_id_assoc _

theorem Along.adjoin_one [IsIso z] (h : Along q p i' f g r)
    (t : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U))
    (u : observed p t z (f'.onPreimage q).section₀ = 1) :
    Along q p (adjoin z i') (together f f') g r := by
  have x := Along.evaluate_at (f':=f') z _ (adjoin_evaluate z i') h t
  rwa [u,mul_one] at x

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
