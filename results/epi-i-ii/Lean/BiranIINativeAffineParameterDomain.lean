import BiranIINativeFiniteOrderedParameterGeometry
import BiranIINativeAffineRationalTensorDomain
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.TensorProduct.Maps

/-! Integrality of the actual ordered affine chart parameter coproduct
over an algebraically closed field. The split embedding of a successor
roster into its initial factor tensor the tail uses the actual
coproduct inclusions. No independent ring model is substituted. -/
namespace BiranII.NativeAffineParameterDomain
open CategoryTheory CategoryTheory.Limits
open BiranII.NativeAffineMarkParameterRing BiranII.NativeAffineRationalTensorDomain
open scoped TensorProduct
open BiranII.NativeFiniteOrderedParameterRing BiranII.NativeFiniteOrderedParameterGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

private theorem parameter_hom_ext {n : ℕ} (A : Fin n → CommAlgCat.{u} k)
    {R : Type u} [CommRing R] [Algebra k R]
    (f g : orderedParameterRing A →ₐ[k] R)
    (h : ∀ i x, f (orderedParameterInclusion A i x) = g (orderedParameterInclusion A i x)) :
    f = g := by
  let q (i : Fin n) : A i →ₐ[k] R := g.comp (orderedParameterInclusion A i)
  exact (orderedParameterPoint_unique A q f h).trans
    (orderedParameterPoint_unique A q g (fun _ _ => rfl)).symm

private theorem empty_parameter_domain (A : Fin 0 → CommAlgCat.{u} k) :
    IsDomain (orderedParameterRing A) := by
  let f : orderedParameterRing A →ₐ[k] k :=
    orderedParameterPoint A (fun i => Fin.elim0 i)
  let g : k →ₐ[k] orderedParameterRing A := Algebra.ofId k (orderedParameterRing A)
  have h : g.comp f = AlgHom.id k (orderedParameterRing A) :=
    parameter_hom_ext A _ _ (fun i => Fin.elim0 i)
  have hi : Function.LeftInverse g f := fun x => AlgHom.congr_fun h x
  exact Function.Injective.isDomain f hi.injective

theorem actual_parameter_succ_tensor_embedding {n : ℕ}
    (A : Fin (n+1) → CommAlgCat.{u} k) :
    let B : Fin n → CommAlgCat.{u} k := fun i => A i.succ
    ∃ f : orderedParameterRing A →ₐ[k] (A 0 ⊗[k] orderedParameterRing B),
      Function.Injective f ∧
      (∀ x : A 0, f (orderedParameterInclusion A 0 x) =
        (Algebra.TensorProduct.includeLeft : A 0 →ₐ[k] A 0 ⊗[k] orderedParameterRing B) x) ∧
      (∀ (i : Fin n) (x : B i), f (orderedParameterInclusion A i.succ x) =
        (Algebra.TensorProduct.includeRight : orderedParameterRing B →ₐ[k] A 0 ⊗[k] orderedParameterRing B)
          (orderedParameterInclusion B i x)) := by
  dsimp only
  let B : Fin n → CommAlgCat.{u} k := fun i => A i.succ
  let T := orderedParameterRing B
  let l : A 0 →ₐ[k] A 0 ⊗[k] T := Algebra.TensorProduct.includeLeft
  let r : T →ₐ[k] A 0 ⊗[k] T := Algebra.TensorProduct.includeRight
  let q : ∀ i, A i →ₐ[k] A 0 ⊗[k] T :=
    Fin.cases l (fun i => r.comp (orderedParameterInclusion B i))
  let F := orderedParameterPoint A q
  let a : A 0 →ₐ[k] orderedParameterRing A := orderedParameterInclusion A 0
  let b : T →ₐ[k] orderedParameterRing A :=
    orderedParameterPoint B (fun i => orderedParameterInclusion A i.succ)
  let hc : ∀ x y, Commute (a x) (b y) := fun x y => Commute.all (a x) (b y)
  let G : (A 0 ⊗[k] T) →ₐ[k] orderedParameterRing A :=
    Algebra.TensorProduct.lift a b hc
  have hF0 (x : A 0) : F (orderedParameterInclusion A 0 x) = l x :=
    (orderedParameterPoint_inclusion A q 0 x).trans (by rfl)
  have hFs (i : Fin n) (x : B i) :
      F (orderedParameterInclusion A i.succ x) = r (orderedParameterInclusion B i x) :=
    (orderedParameterPoint_inclusion A q i.succ x).trans (by rfl)
  have hGl (x : A 0) : G (l x) = a x :=
    AlgHom.congr_fun (Algebra.TensorProduct.lift_comp_includeLeft a b hc) x
  have hGr (y : T) : G (r y) = b y :=
    AlgHom.congr_fun (Algebra.TensorProduct.lift_comp_includeRight' a b hc) y
  have hGF : G.comp F = AlgHom.id k (orderedParameterRing A) := by
    apply parameter_hom_ext A
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro x
      calc
        G (F (orderedParameterInclusion A 0 x)) = G (l x) := congrArg G (hF0 x)
        _ = orderedParameterInclusion A 0 x := hGl x
    · intro x
      calc
        G (F (orderedParameterInclusion A j.succ x)) = G (r (orderedParameterInclusion B j x)) :=
          congrArg G (hFs j x)
        _ = b (orderedParameterInclusion B j x) := hGr _
        _ = orderedParameterInclusion A j.succ x :=
          orderedParameterPoint_inclusion B (fun i => orderedParameterInclusion A i.succ) j x
  have hi : Function.LeftInverse G F := fun x => AlgHom.congr_fun hGF x
  exact ⟨F,hi.injective,hF0,hFs⟩

theorem actual_finite_parameter_ring_domain_fin [IsAlgClosed k] (n : ℕ) :
    ∀ (A : Fin n → CommAlgCat.{u} k), (∀ i, IsDomain (A i)) →
      (∀ i, Algebra.FiniteType k (A i)) → IsDomain (orderedParameterRing A) := by
  induction n with
  | zero =>
      intro A _ _
      exact empty_parameter_domain A
  | succ n ih =>
      intro A hD hFt
      let B : Fin n → CommAlgCat.{u} k := fun i => A i.succ
      let T := orderedParameterRing B
      let _ : IsDomain T := ih B (fun i => hD i.succ) (fun i => hFt i.succ)
      let _ : IsDomain (A 0) := hD 0
      let _ : Algebra.FiniteType k (A 0) := hFt 0
      let _ : IsDomain (A 0 ⊗[k] T) :=
        actual_affine_tensor_domain_of_rational_separation k (A 0) T
          (fun a ha => actual_affine_rational_point_detects_nonzero k (A 0) a ha)
      obtain ⟨f,hf,_,_⟩ := actual_parameter_succ_tensor_embedding A
      exact Function.Injective.isDomain f hf

theorem actual_finite_parameter_ring_domain [IsAlgClosed k]
    {ι : Type u} [Fintype ι] (A : ι → CommAlgCat.{u} k)
    (hD : ∀ i, IsDomain (A i)) (hFt : ∀ i, Algebra.FiniteType k (A i)) :
    IsDomain (parameterRing A) := by
  classical
  let e := Fintype.equivFin ι
  let B := A ∘ e.symm
  let _ : IsDomain (orderedParameterRing B) :=
    actual_finite_parameter_ring_domain_fin (Fintype.card ι) B
      (fun i => hD (e.symm i)) (fun i => hFt (e.symm i))
  let E := orderedParameterReindex A e.symm
  exact Function.Injective.isDomain E.symm E.symm.injective

end
end BiranII.NativeAffineParameterDomain
