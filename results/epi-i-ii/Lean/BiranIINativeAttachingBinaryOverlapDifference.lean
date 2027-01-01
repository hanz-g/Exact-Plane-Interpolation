import BiranIINativeAttachingBinaryOverlapSum
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! Actual difference surjectivity on the intersection of the two
original attaching opens, from the native product-open sum. The
comparison is only the actual equality D(X₀X₁)=D(X₀)∩D(X₁). -/
namespace BiranII.NativeAttachingBinaryOverlapDifference
open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.NativeAttachingBinaryProjectiveForms BiranII.NativeAttachingBinaryOverlapSum
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_attaching_binary_overlap_difference_surjective
    (k : Type u) [Field k] (n : ℕ) :
    let U := baseOpen k firstAttachingLabel
    let V := baseOpen k secondAttachingLabel
    let O := Proj.twistingSheaf (attachingGrading k) (n:ℤ)
    Function.Surjective (fun p : Γ(O,U) × Γ(O,V) =>
      O.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op p.1 -
      O.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op p.2) := by
  intro U V O s
  let W := Proj.basicOpen (attachingGrading k)
    ((X firstAttachingLabel : MvPolynomial AttachingLabels k)*X secondAttachingLabel)
  have hW : W = U ⊓ V := Proj.basicOpen_mul (attachingGrading k) (X firstAttachingLabel) (X secondAttachingLabel)
  let l : W ⟶ U ⊓ V := eqToHom hW
  let _ : IsIso l := inferInstanceAs (IsIso (eqToHom hW))
  have hInj : Function.Injective (O.presheaf.map l.op) :=
    ((ConcreteCategory.isIso_iff_bijective (O.presheaf.map l.op)).mp inferInstance).1
  let sW := O.presheaf.map l.op s
  obtain ⟨p,q,hpq⟩ := actual_attaching_binary_product_open_sum k n sW
  let l₀ : U ⊓ V ⟶ U := homOfLE inf_le_left
  let l₁ : U ⊓ V ⟶ V := homOfLE inf_le_right
  have hp : O.presheaf.map l.op (O.presheaf.map l₀.op p) =
      O.presheaf.map (homOfLE (hW.le.trans inf_le_left)).op p := by
    have he := (ConcreteCategory.congr_hom (O.presheaf.map_comp l₀.op l.op) p).symm
    change _ = O.presheaf.map (l ≫ l₀).op p at he
    exact he.trans (congrArg (fun j : W ⟶ U => O.presheaf.map j.op p)
      (Subsingleton.elim _ _))
  have hq : O.presheaf.map l.op (O.presheaf.map l₁.op q) =
      O.presheaf.map (homOfLE (hW.le.trans inf_le_right)).op q := by
    have he := (ConcreteCategory.congr_hom (O.presheaf.map_comp l₁.op l.op) q).symm
    change _ = O.presheaf.map (l ≫ l₁).op q at he
    exact he.trans (congrArg (fun j : W ⟶ V => O.presheaf.map j.op q)
      (Subsingleton.elim _ _))
  refine ⟨(p,-q),hInj ?_⟩
  change O.presheaf.map l.op (O.presheaf.map l₀.op p - O.presheaf.map l₁.op (-q)) = sW
  have hneg : O.presheaf.map l₁.op (-q) = -(O.presheaf.map l₁.op q) :=
    map_neg (O.presheaf.map l₁.op).hom q
  calc
    _ = O.presheaf.map l.op (O.presheaf.map l₀.op p + O.presheaf.map l₁.op q) :=
      congrArg (fun z : Γ(O,U ⊓ V) => O.presheaf.map l.op z)
        ((congrArg (fun z : Γ(O,U ⊓ V) => O.presheaf.map l₀.op p - z) hneg).trans
          (sub_neg_eq_add _ _))
    _ = O.presheaf.map l.op (O.presheaf.map l₀.op p) +
        O.presheaf.map l.op (O.presheaf.map l₁.op q) :=
      map_add (O.presheaf.map l.op).hom _ _
    _ = O.presheaf.map (homOfLE (hW.le.trans inf_le_left)).op p +
        O.presheaf.map (homOfLE (hW.le.trans inf_le_right)).op q :=
      congrArg₂ (fun a b : Γ(O,W) => a+b) hp hq
    _ = sW := hpq.symm

end
end BiranII.NativeAttachingBinaryOverlapDifference
