import BiranIINativeIrreducibleParameterProduct
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-! Finite independent parameter families in Paper II Lemma 2.5.
The product is the genuine categorical product of the actual schemes
over the same separably closed field. Binary products are the actual
fibre products, and the empty product is the ground scheme. -/
namespace BiranII.NativeIrreducibleFiniteParameterProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativeIrreducibleParameterProduct
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_irreducible_finite_parameter_product
    {k : Type u} [Field k] [IsSepClosed k] {ι : Type w} [Finite ι]
    (A : ι → Over (Spec (CommRingCat.of k)))
    (h : ∀ i, IrreducibleSpace (A i).left) :
    IrreducibleSpace (∏ᶜ A).left := by
  let B := Spec (CommRingCat.of k)
  let P : ObjectProperty (Over B) := fun T => IrreducibleSpace T.left
  let _ : P.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) :=
    ⟨by
      rintro T ⟨p⟩
      have ht : IsTerminal T :=
        (IsLimit.equivOfNatIsoOfIso p.diag.uniqueFromEmpty _ _
          (by exact Cone.ext (Iso.refl _) (by rintro ⟨⟨⟩⟩))).toFun p.isLimit
      let e : Over.mk (𝟙 B) ≅ T := IsLimit.conePointUniqueUpToIso Over.mkIdTerminal ht
      let e' : B ≅ T.left := (Over.forget B).mapIso e
      change IrreducibleSpace T.left
      exact e'.hom.homeomorph.irreducibleSpace_iff.mp
        (inferInstance : IrreducibleSpace B)⟩
  let _ : P.IsClosedUnderBinaryProducts :=
    ⟨by
      rintro T ⟨p⟩
      let L := p.diag.obj ⟨.left⟩
      let R := p.diag.obj ⟨.right⟩
      let _ : IrreducibleSpace L.left := p.prop_diag_obj ⟨.left⟩
      let _ : IrreducibleSpace R.left := p.prop_diag_obj ⟨.right⟩
      let e : L ⨯ R ≅ T := IsLimit.conePointUniqueUpToIso
        (prodIsProd L R)
        ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).invFun p.isLimit)
      let e' : (pullback L.hom R.hom : Scheme.{u}) ≅ T.left :=
        (Over.prodLeftIsoPullback L R).symm ≪≫ (Over.forget B).mapIso e
      have hPB : IrreducibleSpace (pullback L.hom R.hom : Scheme.{u}) :=
        actual_native_irreducible_parameter_pullback (k := k) L.hom R.hom
      change IrreducibleSpace T.left
      exact e'.hom.homeomorph.irreducibleSpace_iff.mp hPB⟩
  let _ : P.IsClosedUnderFiniteProducts := .mk'
  exact P.prop_product (f := A) h

end
end BiranII.NativeIrreducibleFiniteParameterProduct
