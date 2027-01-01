import BiranIINativeAffineParameterDomain
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.MvPolynomial.Rename

/-! The actual affine parameter coproduct of a finite heterogeneous
marked roster is of finite type, with its *literal* factor inclusions.
Together with its existing native domain theorem, rational evaluation
at actual chart tuples detects every nonzero coefficient. This is the
dense rational input for simultaneous collision matrices with different
charts at different original centres. -/
namespace BiranII.NativeHeterogeneousCollisionParameterFiniteType
open NativeAffineMarkParameterRing NativeAffineParameterDomain
open NativeAffineRationalTensorDomain
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_finite_parameter_ring_finiteType
    {k : Type u} [Field k] {I : Type u} [Fintype I]
    (A : I → CommAlgCat.{u} k) (hFt : ∀ i, Algebra.FiniteType k (A i)) :
    Algebra.FiniteType k (parameterRing A) := by
  classical
  choose n f hf using fun i => (Algebra.FiniteType.iff_quotient_mvPolynomial''
    (R := k) (S := A i)).mp (hFt i)
  let G : (Σ i, Fin (n i)) → parameterRing A := fun z =>
    parameterInclusion A z.1 (f z.1 (MvPolynomial.X z.2))
  let F : MvPolynomial (Σ i, Fin (n i)) k →ₐ[k] parameterRing A := MvPolynomial.aeval G
  have hF (i : I) :
      F.comp (MvPolynomial.rename (Sigma.mk i)) = (parameterInclusion A i).comp (f i) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply,MvPolynomial.rename_X]
    exact MvPolynomial.aeval_X G ⟨i,j⟩
  have hMem (i : I) (x : A i) : parameterInclusion A i x ∈ F.range := by
    obtain ⟨z,hz⟩ := hf i x
    apply (AlgHom.mem_range F).mpr
    refine ⟨MvPolynomial.rename (Sigma.mk i) z,?_⟩
    exact (AlgHom.congr_fun (hF i) z).trans (congrArg (parameterInclusion A i) hz)
  let q (i : I) : A i →ₐ[k] F.range :=
    (parameterInclusion A i).codRestrict F.range (hMem i)
  let H : parameterRing A →ₐ[k] F.range := parameterPoint A q
  have hH₁ : F.range.val.comp H = parameterPoint A (parameterInclusion A) :=
    parameterPoint_unique A (parameterInclusion A) (F.range.val.comp H)
      (fun i x => congrArg Subtype.val (parameterPoint_inclusion A q i x))
  have hH₂ : AlgHom.id k (parameterRing A) = parameterPoint A (parameterInclusion A) :=
    parameterPoint_unique A (parameterInclusion A) (AlgHom.id k (parameterRing A)) (fun _ _ => rfl)
  have hH : F.range.val.comp H = AlgHom.id k (parameterRing A) := hH₁.trans hH₂.symm
  apply (Algebra.FiniteType.iff_quotient_mvPolynomial' (R := k) (S := parameterRing A)).mpr
  refine ⟨Σ i, Fin (n i),inferInstance,F,?_⟩
  intro x
  have he : (H x).val = x := AlgHom.congr_fun hH x
  have hx : x ∈ F.range := he ▸ (H x).property
  exact (AlgHom.mem_range F).mp hx

theorem actual_native_finite_parameter_rational_separation
    {k : Type u} [Field k] [IsAlgClosed k] {I : Type u} [Fintype I]
    (A : I → CommAlgCat.{u} k) (hD : ∀ i, IsDomain (A i))
    (hFt : ∀ i, Algebra.FiniteType k (A i)) (a : parameterRing A) (ha : a ≠ 0) :
    ∃ q : ∀ i, A i →ₐ[k] k, parameterPoint A q a ≠ 0 := by
  let _ : IsDomain (parameterRing A) := actual_finite_parameter_ring_domain A hD hFt
  let _ : Algebra.FiniteType k (parameterRing A) := actual_native_finite_parameter_ring_finiteType A hFt
  obtain ⟨e,he⟩ := actual_affine_rational_point_detects_nonzero k (parameterRing A) a ha
  let q (i : I) := e.comp (parameterInclusion A i)
  have hEq : e = parameterPoint A q := parameterPoint_unique A q e (fun _ _ => rfl)
  exact ⟨q,hEq ▸ he⟩

end
end BiranII.NativeHeterogeneousCollisionParameterFiniteType
