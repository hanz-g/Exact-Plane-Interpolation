import EPIPaperIScalarAuxiliaryFunctional
import EPIPaperIScalarComponentsFromCuts

/-! The two ambient lines can be framed together away from the auxiliary ideal -/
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

theorem around_spec (L : InvertibleSheaf X) (w : SpecOf K ⟶ X) :
    ∃ V : X.Opens, ⊤ ≤ w ⁻¹ᵁ V ∧ Nonempty (LineFrame L.obj V) := by
  let a : SpecOf K := (⊥ : PrimeSpectrum K)
  obtain ⟨V,h,f⟩ := line_around L (w a)
  refine ⟨V,fun b _ => ?_,f⟩
  rw [Subsingleton.elim b a]
  exact h

theorem shared_outside (M N : X.Modules) [isInvertible X M] [isInvertible X N]
    (d : I.comap D.left = ⊤) (y : Bool) :
    ∃ V : X.Opens, V ≤ I.support.compl ∧ Nonempty (LineFrame M V) ∧ Nonempty (LineFrame N V) ∧
      ⊤ ≤ (D.first y) ⁻¹ᵁ (D.left ⁻¹ᵁ V) ∧ ⊤ ≤ (D.second y) ⁻¹ᵁ (D.right ⁻¹ᵁ V) := by
  obtain ⟨V,h,⟨u⟩⟩ := around_spec (⟨M,inferInstance⟩ : InvertibleSheaf X) (D.first y ≫ D.left)
  obtain ⟨W,k,⟨v⟩⟩ := around_spec (⟨N,inferInstance⟩ : InvertibleSheaf X) (D.first y ≫ D.left)
  have t : ⊤ ≤ (D.first y ≫ D.left) ⁻¹ᵁ I.support.compl := by
    rw [Scheme.Hom.comp_preimage,top_unique (avoids_cut d),Scheme.Hom.preimage_top]
  have a : ⊤ ≤ (D.first y ≫ D.left) ⁻¹ᵁ (I.support.compl ⊓ (V ⊓ W)) := by
    rw [Scheme.Hom.preimage_inf,Scheme.Hom.preimage_inf]
    exact le_inf t (le_inf h k)
  refine ⟨_,inf_le_left,⟨u.restrict (homOfLE (inf_le_right.trans inf_le_left))⟩,
    ⟨v.restrict (homOfLE (inf_le_right.trans inf_le_right))⟩,a,?_⟩
  rw [D.meet] at a
  exact a

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
