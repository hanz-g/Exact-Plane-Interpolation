import EPIPaperIActualInitialWeightPairLocalPolynomialMaps
import Mathlib.LinearAlgebra.Isomorphisms

/-! The two actual local surjections have the same kernel. Their
quotient comparison is the exact degree-m polynomial module over
R/(x,t), with the original weighted representative readback. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open MvPolynomial RingTheory.Sequence
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

/-- Both actual surjections from the same homogeneous forms have the
same kernel, by the exact original weighted representative criterion. -/
theorem initialWeightPolynomialLayerMap_ker_eq (x t : R) (ν m r : ℕ)
    (hr : r < ν) (hreg : IsWeaklyRegular R [x,t]) :
    LinearMap.ker (initialWeightPolynomialLayerMap x t ν m r) =
      LinearMap.ker (initialWeightPolynomialReduction (Ideal.span ({x,t} : Set R)) m) := by
  ext F
  simp only [LinearMap.mem_ker]
  change (initialWeightIdealLayerKernel x t ν (ν*m+r)).mkQ
    (initialWeightPolynomialLayerNumerator x t ν m r F) = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change (initialWeightPolynomialLayerNumerator x t ν m r F : R) ∈
    initialWeightIdeal x t ν (ν*m+r+1) ↔ _
  rw [initialWeightPolynomialLayerNumerator_apply]
  have hg : initialWeightPolynomialReduction (Ideal.span ({x,t} : Set R)) m F = 0 ↔
      F.val.map (Ideal.Quotient.mk (Ideal.span ({x,t} : Set R))) = 0 := by
    constructor
    · intro h
      have h' := congrArg (fun z : (homogeneousSubmodule (Fin 2) (R ⧸ Ideal.span ({x,t} : Set R)) m).restrictScalars R => z.val) h
      change (initialWeightPolynomialReduction (Ideal.span ({x,t} : Set R)) m F : MvPolynomial (Fin 2) (R ⧸ Ideal.span ({x,t} : Set R))) = 0 at h'
      exact (initialWeightPolynomialReduction_apply _ m F).symm.trans h'
    · intro h
      exact Subtype.ext ((initialWeightPolynomialReduction_apply _ m F).trans h)
  rw [hg]
  simpa only [map_zero,sub_zero] using
    initialWeightPair_homogeneous_eval_same_iff x t ν m r hr hreg F.val 0
      F.property (MvPolynomial.isHomogeneous_zero (Fin 2) R m)

/-- Two surjections from the same module with equal kernels have the
same quotient comparison, preserving each representative. Work in the
typed linear carriers before substituting the native polynomial types. -/
private theorem sameKernelSurjectionsEquiv
    {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] P) (g : M →ₗ[R] N)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hk : LinearMap.ker f = LinearMap.ker g) :
    ∃ e : N ≃ₗ[R] P, ∀ z : M, e (g z) = f z := by
  let ef := f.quotKerEquivOfSurjective hf
  let eg := g.quotKerEquivOfSurjective hg
  let K := Submodule.quotEquivOfEq _ _ hk.symm
  refine ⟨eg.symm ≪≫ₗ K ≪≫ₗ ef,?_⟩
  intro z
  change ef (K (eg.symm (g z))) = f z
  have hgF : eg (Submodule.Quotient.mk z) = g z := rfl
  have hg' : eg.symm (g z) = Submodule.Quotient.mk z :=
    eg.symm_apply_eq.mpr hgF.symm
  have hKF : K (Submodule.Quotient.mk z) = Submodule.Quotient.mk z := rfl
  have hfF : ef (Submodule.Quotient.mk z) = f z := rfl
  rw [hg',hKF,hfF]

/-- The actual weighted layer is the degree-m homogeneous polynomial
module over the actual curve quotient, with every original weighted
representative read back by the canonical evaluation. -/
theorem initialWeightPair_local_polynomial_equiv (x t : R) (ν m r : ℕ)
    (hr : r < ν) (hreg : IsWeaklyRegular R [x,t]) :
    ∃ e : ((homogeneousSubmodule (Fin 2) (R ⧸ Ideal.span ({x,t} : Set R)) m).restrictScalars R)
        ≃ₗ[R] (↥(initialWeightIdeal x t ν (ν*m+r)) ⧸ initialWeightIdealLayerKernel x t ν (ν*m+r)),
      ∀ (F : homogeneousSubmodule (Fin 2) R m)
        (b : initialWeightIdeal x t ν (ν*m+r)),
        (b : R) = t^r*F.val.eval (initialWeightPair x t ν) →
        e (initialWeightPolynomialReduction (Ideal.span ({x,t} : Set R)) m F) =
          (initialWeightIdealLayerKernel x t ν (ν*m+r)).mkQ b := by
  let J := Ideal.span ({x,t} : Set R)
  let f := initialWeightPolynomialLayerMap x t ν m r
  let g := initialWeightPolynomialReduction J m
  have hf : Function.Surjective f := initialWeightPolynomialLayerMap_surjective x t ν m r hr
  have hg : Function.Surjective g := initialWeightPolynomialReduction_surjective J m
  have hker : LinearMap.ker f = LinearMap.ker g :=
    initialWeightPolynomialLayerMap_ker_eq x t ν m r hr hreg
  obtain ⟨e,he⟩ := sameKernelSurjectionsEquiv
    (R := R) (M := ↥(homogeneousSubmodule (Fin 2) R m))
    (N := ↥((homogeneousSubmodule (Fin 2) (R ⧸ J) m).restrictScalars R))
    (P := ↥(initialWeightIdeal x t ν (ν*m+r)) ⧸ initialWeightIdealLayerKernel x t ν (ν*m+r))
    f g hf hg hker
  refine ⟨e,?_⟩
  intro F b hb
  exact (he F).trans (initialWeightPolynomialLayerMap_apply x t ν m r F b hb)

end
end EPIPaperI.ActualInitialWeightIdeals
