import EPINativeIntegralCurveHOne
import EPINativeHopfDimension
import EPINativeIntegralCurveCup
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Clifford's inequality on an integral proper (possibly singular)
curve, without singular Serre duality: the literal H¹ multiplication
by a nonzero section is surjective, so the cup-dual bilinear map has
no zero divisors, and Hopf's dimension lemma applies. -/
namespace EPI.NativeIntegralCurveClifford
open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The dual cup pairing H⁰(L) × H¹(L)^* → H¹(𝒪)^*. The
construction is valid without regularity or dualizing sheaves. -/
def sectionHOneDual (L : InvertibleSheaf X) :
    Cohomology L.obj 0 →ₗ[k] Module.Dual k (Cohomology L.obj 1) →ₗ[k]
      Module.Dual k (Cohomology (𝟙_ X.Modules) 1) :=
  let U : X.Modules := 𝟙_ X.Modules
  let T : (Cohomology U 1 →ₗ[k] Cohomology L.obj 1) →ₗ[k]
      Module.Dual k (Cohomology L.obj 1) →ₗ[k] Module.Dual k (Cohomology U 1) :=
    Module.Dual.transpose
  T.comp (sectionHOneCup k L)

section Integral
variable [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
  [RelativeDimensionLE 1 (X ↘ Spec (.of k))]

theorem sectionHOneDual_no_zero_divisors (L : InvertibleSheaf X)
    (s : Cohomology L.obj 0) (f : Module.Dual k (Cohomology L.obj 1))
    (h : sectionHOneDual k L s f = 0) : s = 0 ∨ f = 0 := by
  by_cases hs : s = 0
  · exact Or.inl hs
  · right
    have hv : cohomologyZeroBaseLinearEquiv k X L.obj s ≠ 0 :=
      fun hz => hs ((cohomologyZeroBaseLinearEquiv k X L.obj).injective
        (hz.trans (map_zero _).symm))
    have hSurj : Function.Surjective (sectionHOneCup k L s) := by
      rw [sectionHOneCup_eq]
      exact EPI.NativeIntegralCurveHOne.actual_native_nonzero_section_HOne_surjective k L _ hv
    apply LinearMap.dualMap_injective_of_surjective hSurj
    rw [map_zero]
    exact h

variable [IsAlgClosed k]

theorem actual_native_integral_curve_hopf_HZero_HOne (L : InvertibleSheaf X)
    (h₀ : 0 < finrank k (Cohomology L.obj 0))
    (h₁ : 0 < finrank k (Cohomology L.obj 1)) :
    finrank k (Cohomology L.obj 0) + finrank k (Cohomology L.obj 1) - 1 ≤
      finrank k (Cohomology (𝟙_ X.Modules) 1) := by
  let U : X.Modules := 𝟙_ X.Modules
  let : FiniteDimensional k (Cohomology L.obj 0) := finite_cohomology_of_isProper k L.obj 0
  let : FiniteDimensional k (Cohomology L.obj 1) := finite_cohomology_of_isProper k L.obj 1
  let : FiniteDimensional k (Cohomology U 1) := finite_cohomology_of_isProper k U 1
  have hDual : 0 < finrank k (Module.Dual k (Cohomology L.obj 1)) := by
    rwa [Subspace.dual_finrank_eq]
  have h := EPI.NativeHopf.bilinear_hopf k (sectionHOneDual k L) h₀ hDual
    (sectionHOneDual_no_zero_divisors k L)
  simpa only [Subspace.dual_finrank_eq] using h

/-- The actual special line-bundle Clifford bound on the same proper
integral curve, allowing singularities. This proves the integral-member
Clifford estimate used in Paper II Lemma 11.3. -/
theorem actual_native_integral_curve_clifford (L : InvertibleSheaf X)
    (h₀ : 0 < finrank k (Cohomology L.obj 0))
    (h₁ : 0 < finrank k (Cohomology L.obj 1)) :
    2 * (finrank k (Cohomology L.obj 0) : ℤ) ≤ L.eulerDegree k + 2 := by
  have hc := actual_native_integral_curve_hopf_HZero_HOne k L h₀ h₁
  let e := cohomologyBaseLinearEquivOfIso k (InvertibleSheaf.trivialObjIsoUnit X) 1
  have he : finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) =
      finrank k (Cohomology (𝟙_ X.Modules) 1) := e.finrank_eq
  have hUnit : finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 :=
    finrank_cohomology_zero_trivial_eq_one_of_surjective k
      (X.bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace k).surjective
  have hDeg := L.eulerDegree_eq_finrank_sub k
  omega

end Integral
end
end EPI.NativeIntegralCurveClifford
