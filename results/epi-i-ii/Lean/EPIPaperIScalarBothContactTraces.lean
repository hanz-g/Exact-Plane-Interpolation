import EPIPaperIScalarReadCompositeFiber

/-! A single comparison with the old surface and a trace determine both frame readings -/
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
open Functor.LaxMonoidal
variable {l : W ⟶ X} {k : Y ⟶ W} (c : D.left = k ≫ l)
    (n : (pullback l).obj M ≅ (pullback l).obj N)
    (v : (pullback D.right).obj (M ⊗ F) ≅ (pullback D.right).obj N)
    (z₀ : (pullback D.left).obj F ⟶ 𝟙_ Y.Modules)
    (z : (pullback D.right).obj F ⟶ 𝟙_ Z.Modules)

include c in
theorem TwoEnds.through_old (b : Bool) :
    D.first b ≫ D.left = (D.first b ≫ k) ≫ l := by
  rw [c,Category.assoc]

theorem TwoEnds.read_contact [IsIso z₀]
    (d : X ⟶ Spec (.of (PowerSeries K)))
    (hc : ∀ y, (D.first y ≫ D.left) ≫ d =
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))
    (ha : ∀ y, a y ≠ 0)
    (h : ∀ y, μ (pullback (D.first y ≫ D.left)) M F ≫ (inFiber (D.meet y) v).hom =
      evaluate (inFiber (TwoEnds.through_old c y) n).hom (atNode (D.meet y) z))
    (j : ∀ y, ∃ (U : X.Opens) (_ : LineFrame M U) (_ : LineFrame N U)
        (f : LineFrame F U) (t : ⊤ ≤ (D.first y) ⁻¹ᵁ (D.left ⁻¹ᵁ U))
        (t' : ⊤ ≤ (D.second y) ⁻¹ᵁ (D.right ⁻¹ᵁ U)),
      observed (D.first y) t z₀ (f.onPreimage D.left).section₀ = 1 ∧
        a y * observed (D.second y) t' z (f.onPreimage D.right).section₀ = b y) :
    D.Read (M ⊗ F) N a b := by
  refine ⟨adjoin z₀ (inFiber c n),v,fun y => ?_⟩
  obtain ⟨U,f,g,t,t₁,t₂,u,hv⟩ := j y
  have d₀ : ⊤ ≤ ((D.first y ≫ k) ≫ l) ⁻¹ᵁ U := by
    rw [← TwoEnds.through_old c y]
    exact t₁
  have d₁ := hc y
  rw [TwoEnds.through_old c y] at d₁
  obtain ⟨f₀,fv⟩ := Along.prescribe (p:=D.first y ≫ k) d₀ n f g d d₁ (ha y)
  refine ⟨U,together f₀ t,g,fv.old_value c z₀ t₁ u,?_⟩
  rw [← hv]
  exact Along.transfer z v (D.meet y) (TwoEnds.through_old c y) fv (h y) t₂

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
