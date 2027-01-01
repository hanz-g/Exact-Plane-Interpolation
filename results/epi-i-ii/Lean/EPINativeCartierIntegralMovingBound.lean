import EPINativeCartierMovingRestriction
import EPINativeIntegralCurveClifford
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Adjunction

/-! Paper II Lemma 11.3, integral-member branch. The actual inverse
Cartier ideal line, its restriction to the same integral member, the
surface self-intersection and the linear Euler term are all native.
No smoothness of the integral member is used. -/
namespace EPI.NativeCartierIntegralMovingBound
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_integral_member_moving_bound
    (k : Type u) [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [X.IsProjectiveOver k] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hdim : topologicalKrullDim X ≤ 2)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    [IsIntegral I.subscheme] (hC : topologicalKrullDim I.subscheme ≤ 1)
    (hSquare : 0 ≤ classIntersectionNumber k X (mk hI.toInvertibleSheaf)⁻¹
      (mk hI.toInvertibleSheaf)⁻¹)
    (hLinear : eulerCharLinearForm k hdim
      (Additive.ofMul (mk hI.toInvertibleSheaf)⁻¹) ≤ 0) :
    2 * (Module.finrank k (Cohomology hI.toInvertibleSheaf.dual.obj 0) : ℤ) ≤
      classIntersectionNumber k X (mk hI.toInvertibleSheaf)⁻¹
        (mk hI.toInvertibleSheaf)⁻¹ + 4 := by
  let : I.subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  let : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  let : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hC
  let A := hI.toInvertibleSheaf
  let M := A.dual
  let N := (InvertibleSheaf.pullback I.subschemeι).obj M
  let a : LineBundleClass X := (mk A)⁻¹
  let b : ℤ := classIntersectionNumber k X a a
  have hB : 0 ≤ b := hSquare
  have hL : eulerCharLinearForm k hdim (Additive.ofMul a) ≤ 0 := hLinear
  have hRes : Module.finrank k (Cohomology M.obj 0) ≤
      1 + Module.finrank k (Cohomology N.obj 0) :=
    EPI.NativeCartierMovingRestriction.actual_native_cartier_moving_line_restriction_HZero k I hI
  have hRead : N.eulerDegree k = b := by
    calc
      _ = LineBundleClass.intersectionNumber k I.subschemeι (mk M) :=
        (LineBundleClass.intersectionNumber_mk k I.subschemeι M).symm
      _ = LineBundleClass.intersectionNumber k I.subschemeι a :=
        congrArg (LineBundleClass.intersectionNumber k I.subschemeι) (inv_mk A).symm
      _ = b := (classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hC a).symm
  change 2 * (Module.finrank k (Cohomology M.obj 0) : ℤ) ≤ b + 4
  by_cases h₀ : Module.finrank k (Cohomology N.obj 0) = 0
  · omega
  by_cases h₁ : Module.finrank k (Cohomology N.obj 1) = 0
  · have hAdj : 2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass I.subscheme) 2 =
        eulerCharLinearForm k hdim (Additive.ofMul a) - b :=
      two_mul_eulerCharBelow_subscheme k hdim hI
    rw [LineBundleClass.eulerCharBelow_one, Scheme.Modules.eulerCharBelow_two] at hAdj
    have hDeg := N.eulerDegree_eq_finrank_sub k
    omega
  · have hCliff := EPI.NativeIntegralCurveClifford.actual_native_integral_curve_clifford k N
      (Nat.pos_of_ne_zero h₀) (Nat.pos_of_ne_zero h₁)
    omega

end
end EPI.NativeCartierIntegralMovingBound
