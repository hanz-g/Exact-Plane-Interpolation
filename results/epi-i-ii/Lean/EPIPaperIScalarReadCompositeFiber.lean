import EPIPaperIScalarTensorWithUnit

/-! A component parametrized through the old surface keeps its old frame values -/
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

theorem Along.old_arrow {m : W ⟶ Y} {d : SpecOf K ⟶ W} {u : W ⟶ X}
    (c : u = m ≫ q) (h : Along q (d ≫ m) i f g r) :
    Along u d (inFiber c i) f g r := by
  subst u
  exact h.parametrize

theorem Along.old_value {m : W ⟶ Y} {d : SpecOf K ⟶ W} {u : W ⟶ X}
    (c : u = m ≫ q) (h : Along q (d ≫ m) i f g r)
    (l : (pullback u).obj F ⟶ 𝟙_ W.Modules) [IsIso l]
    (t : ⊤ ≤ d ⁻¹ᵁ (u ⁻¹ᵁ U)) (e : observed d t l (f'.onPreimage u).section₀ = 1) :
    Along u d (adjoin l (inFiber c i)) (together f f') g r :=
  Along.adjoin_one l _ (h.old_arrow c) t e

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
