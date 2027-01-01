import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.Topology.KrullDimension.Basic

/-! Proper integral dimension-one schemes have positive degree on
ample classes. This is the actual degree-zero obstruction needed
for strict-old numerical gluing: a nonzero section of an ample
power gives nonnegative degree; degree zero would trivialize
that power and make a proper integral curve quasi-affine with
global sections a field, hence a one-point space. -/
namespace BiranII.NativeProperIntegralCurveAmpleDegree
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_proper_integral_curve_ample_degree_positive
    (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (CommRingCat.of k))]
    [IsProper (X ↘ Spec (CommRingCat.of k))]
    [RelativeDimensionLE 1 (X ↘ Spec (CommRingCat.of k))]
    (hDim : topologicalKrullDim X = 1)
    (a : LineBundleClass X) (ha : a.IsAmple) :
    0 < eulerDegree k a := by
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    (le_of_eq hDim)
  obtain ⟨n,hn,L,hL,s,hx,_hAffine⟩ :=
    ha.exists_isAffineOpen_nonvanishingLocus (genericPoint X)
  have hs : s ≠ 0 := by
    intro h
    rw [h,Scheme.Modules.nonvanishingLocus_zero] at hx
    exact hx
  have hNN := L.eulerDegree_nonneg_of_ne_zero k s hs
  have hPow : L.eulerDegree k = (n : ℤ) * eulerDegree k a := by
    calc
      _ = eulerDegree k (mk L) := (eulerDegree_mk k L).symm
      _ = eulerDegree k (a ^ n) := congrArg (eulerDegree k) hL
      _ = _ := eulerDegree_pow_of_isIntegral k a n
  by_contra hP
  have hZero : L.eulerDegree k = 0 := by
    refine le_antisymm ?_ hNN
    rw [hPow]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) (le_of_not_gt hP)
  have hTriv : mk L = 1 := (L.eulerDegree_eq_zero_iff_of_ne_zero k s hs).mp hZero
  have hEq : a ^ n = 1 := hL.symm.trans hTriv
  have hOne : (1 : LineBundleClass X).IsAmple := hEq ▸ ha.pow hn
  let _ : X.IsQuasiAffine := LineBundleClass.isAmple_one_iff.mp hOne
  let hField := X.isField_globalSections_of_isReduced_of_connectedSpace k
  let _ : Field Γ(X, ⊤) := hField.toField
  let _ : Subsingleton (Spec Γ(X, ⊤)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum Γ(X, ⊤)))
  let _ : Subsingleton X := ⟨fun x y =>
    X.toSpecΓ.isOpenEmbedding.injective (Subsingleton.elim _ _)⟩
  have hDim₀ : topologicalKrullDim X = 0 := TauCeti.topologicalKrullDim_eq_zero_of_subsingleton
  have hbad := hDim₀.symm.trans hDim
  norm_num at hbad

end
end BiranII.NativeProperIntegralCurveAmpleDegree
