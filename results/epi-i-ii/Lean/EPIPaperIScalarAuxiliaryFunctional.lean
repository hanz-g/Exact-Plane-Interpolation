import EPIPaperIBridgeComparisonReadTwoBridges
import EPIPaperIScalarPresentCut

/-! Transferring a second cut along a shared presentation reads the quotient of two binary values -/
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
open MonoidalCategory
variable {T : Y.Modules} {S : Y.Opens} {u v : T ⟶ 𝟙_ Y.Modules}
    {I I' : X.IdealSheafData} {σ : Y ⟶ X}
    (pi : Presents q I u) (po : Presents σ I' v)

def reference : (pullback q).obj I.sheaf ≅ (pullback σ).obj I'.sheaf :=
  pi.choose ≪≫ po.choose.symm

theorem reference_eq : (reference pi po).hom ≫ asCut σ I' = pi.choose.hom ≫ v := by
  rw [← po.choose_spec,reference,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc]

theorem reference_value (h : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U)) (hu : U ≤ I.support.compl)
    (k : ⊤ ≤ p ⁻¹ᵁ S) (s : Γ(T,S)) :
    observed p h ((reference pi po).hom ≫ asCut σ I')
        ((outside_ideal hu).onPreimage q).section₀ * observed p k u s =
      observed p k v s := by
  rw [reference_eq]
  have x := observed.cross h k u v (((outside_ideal hu).onPreimage q).via pi.choose) s
  rw [cut_one _ pi.choose_spec h hu,one_mul] at x
  exact x

theorem reference_div (h : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U)) (hu : U ≤ I.support.compl)
    (k : ⊤ ≤ p ⁻¹ᵁ S) (s : Γ(T,S)) (hz : observed p k u s ≠ 0) :
    observed p h ((reference pi po).hom ≫ asCut σ I')
        ((outside_ideal hu).onPreimage q).section₀ =
      observed p k v s / observed p k u s :=
  (eq_div_iff hz).mpr (reference_value pi po h hu k s)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
