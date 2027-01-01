import EPIPaperIOriginalTenNativeH0FiniteDegree

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OriginalTenNativeH0FiniteDegree.Literal

open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue
open EPIPaperI.OriginalCanonicalMarkedFibreH0
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites (closedUnit)
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_glued_actual_native_H0_rank_is_actual_jet_kernel_rank
    {K : Type u} [Field K] (a b : Fin 10 → K) (n : Fin 10 → ℕ)
    (hp : Function.Injective (fun i => (a i, b i))) (D : ℕ) :
    let I := actualMarkedCenter a b
    let Y := originalTwoOpenGlued a b I rfl
    let π := originalTwoOpenProjection a b I rfl
    let J : Y.IdealSheafData :=
      ∏ i, (pullback.fst π (affineSpecAt (a i) (b i) ≫ parameterization K)).ker ^ n i
    let V := Γ(kernel (closedUnit π J D), (⊤ : Y.Opens))
    let σ : K →+* Γ(Y, ⊤) := π.appTop.hom.comp
      ((Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade K)).appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
    letI : Module K V := Module.compHom V σ
    Module.Finite K V ∧
      Module.finrank K V = Module.finrank K (BiranII.atSites n (fun i => (a i, b i)) (D + 1)).ker :=
  original_ten_native_H0_finite_and_jet_finrank a b n hp D

end EPIPaperI.OriginalTenNativeH0FiniteDegree.Literal
