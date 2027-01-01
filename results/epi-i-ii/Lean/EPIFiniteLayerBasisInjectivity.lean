import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A linear map that is a quotient on each relevant finite layer and
whose kernel elements can be inspected on a single such layer. The
intermediate module is not assumed to be finite-dimensional. -/
namespace EPI

universe u v w x y
variable {K : Type u} {M : Type v} {W : Type w} {ι : Type x}
variable [Field K] [AddCommGroup M] [Module K M]
variable [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- To prove injectivity, place each test vector and preimages of all target
basis vectors in one finite layer of exactly the target dimension. Only that
one layer and the target need to be finite. -/
theorem finiteLayerBasis_injective
    (L : ℕ → Type y) [∀ n, AddCommGroup (L n)] [∀ n, Module K (L n)]
    (ρ : ∀ n, L n →ₗ[K] M) (δ : M →ₗ[K] W) (b : Module.Basis ι K W)
    (hfin : ∀ n, Module.Finite K (L n))
    (hdim : ∀ n, Module.finrank K (L n) = Module.finrank K W)
    (hcommon : ∀ x : M, ∃ n, ∃ a : L n, ∃ v : ι → L n,
      ρ n a = x ∧ ∀ i, δ (ρ n (v i)) = b i) :
    Function.Injective δ := by
  refine (injective_iff_map_eq_zero δ).mpr fun x hx => ?_
  obtain ⟨n, a, v, ha, hv⟩ := hcommon x
  let _ : Module.Finite K (L n) := hfin n
  let f : L n →ₗ[K] W := δ.comp (ρ n)
  have hr : LinearMap.range f = ⊤ :=
    (Submodule.eq_top_iff_forall_basis_mem b).mpr fun i =>
      LinearMap.mem_range.mpr ⟨v i, hv i⟩
  have hf : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) (hdim n)).mpr
      (LinearMap.range_eq_top.mp hr)
  have hfa : f a = 0 := (congrArg δ ha).trans hx
  have ha0 : a = 0 := hf (hfa.trans (map_zero f).symm)
  exact ha.symm.trans ((congrArg (ρ n) ha0).trans (map_zero (ρ n)))

end EPI
