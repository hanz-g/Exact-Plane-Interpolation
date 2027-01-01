import EPIPaperIScalarDetectTrace
import EPIPaperIBridgeComparisonOneNonzeroContact

/-! A single nonzero comparison determines the two component isomorphisms and their shared frame values -/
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
variable (m : (pullback D.right).obj M ⊗ (pullback D.right).obj F ⟶ (pullback D.right).obj N)

theorem TwoEnds.read_by_comparison [isInvertible X M] [isInvertible X F] [isInvertible X N] [IsIso z₀]
    (d : X ⟶ Spec (.of (PowerSeries K)))
    (hc : ∀ y, (D.first y ≫ D.left) ≫ d =
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))
    (ha : ∀ y, a y ≠ 0)
    (hb : b false ≠ 0)
    (field : IsField Γ(Z,⊤))
    (iso : Nonempty ((pullback D.right).obj (M ⊗ F) ≅ (pullback D.right).obj N))
    (h : ∀ y, μ (pullback (D.second y)) _ _ ≫ (pullback (D.second y)).map m =
      evaluate (across (D.meet y) (TwoEnds.through_old c y) n).hom
        ((pullback (D.second y)).map z ≫ (pullbackObjUnitIso (D.second y)).hom))
    (j : ∀ y, ∃ (U : X.Opens) (_ : LineFrame M U) (_ : LineFrame N U)
        (f : LineFrame F U) (t : ⊤ ≤ (D.first y) ⁻¹ᵁ (D.left ⁻¹ᵁ U))
        (t' : ⊤ ≤ (D.second y) ⁻¹ᵁ (D.right ⁻¹ᵁ U)),
      observed (D.first y) t z₀ (f.onPreimage D.left).section₀ = 1 ∧
        a y * observed (D.second y) t' z (f.onPreimage D.right).section₀ = b y) :
    D.Read (M ⊗ F) N a b := by
  obtain ⟨U,_,_,f,_,t,_,hf⟩ := j false
  have nz := right_ne_zero_of_mul (hf ▸ hb : a false *
    observed (D.second false) t z (f.onPreimage D.right).section₀ ≠ 0)
  have ne := observed.ne_zero z (D.meet false) f t nz
  obtain ⟨v,hv⟩ := comparison_iso (D.meet false) (TwoEnds.through_old c false)
    n z m field iso (h false) ne
  exact TwoEnds.read_contact c n v z₀ z d hc ha
    (fun y => at_node (D.meet y) (TwoEnds.through_old c y) n z m v hv (h y)) j

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
