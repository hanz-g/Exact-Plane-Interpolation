import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! The actual affine parameter ring of a labelled roster: the
coproduct of the exact original chart coefficient algebras over k.
Its points in any k-algebra are precisely the ordered tuples of the
same chart-valued points. This is not a product of unrelated
coefficient models. -/
namespace BiranII.NativeAffineMarkParameterRing
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [CommRing k] {ι : Type u}

abbrev parameterRing (A : ι → CommAlgCat.{u} k) : CommAlgCat.{u} k :=
  ∐ A

def parameterInclusion (A : ι → CommAlgCat.{u} k) (i : ι) :
    A i →ₐ[k] parameterRing A :=
  (Sigma.ι A i).hom

def parameterPoint (A : ι → CommAlgCat.{u} k)
    {F : Type u} [CommRing F] [Algebra k F]
    (q : ∀ i, A i →ₐ[k] F) : parameterRing A →ₐ[k] F :=
  (Sigma.desc (fun i => CommAlgCat.ofHom (q i))).hom

theorem parameterPoint_inclusion (A : ι → CommAlgCat.{u} k)
    {F : Type u} [CommRing F] [Algebra k F]
    (q : ∀ i, A i →ₐ[k] F) (i : ι) (x : A i) :
    parameterPoint A q (parameterInclusion A i x) = q i x := by
  exact AlgHom.congr_fun
    (congrArg CommAlgCat.Hom.hom
      (Sigma.ι_comp_desc (fun j => CommAlgCat.ofHom (q j)) i)) x

theorem parameterPoint_unique (A : ι → CommAlgCat.{u} k)
    {F : Type u} [CommRing F] [Algebra k F]
    (q : ∀ i, A i →ₐ[k] F) (Q : parameterRing A →ₐ[k] F)
    (hQ : ∀ i x, Q (parameterInclusion A i x) = q i x) :
    Q = parameterPoint A q := by
  have h : CommAlgCat.ofHom Q =
      Sigma.desc (fun i => CommAlgCat.ofHom (q i)) := by
    apply Sigma.hom_ext
    intro i
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact (hQ i x).trans (parameterPoint_inclusion A q i x).symm
  exact congrArg CommAlgCat.Hom.hom h
end
end BiranII.NativeAffineMarkParameterRing
