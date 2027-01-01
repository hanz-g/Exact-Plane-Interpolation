import EPINativeMovingDivisor
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear

/-! The exact native prime-intersection argument for a fixed-free moving
divisor, now exposed on the already chosen M (not reselecting F). This is
the factored hNef/hSq subproof from the strict fixed-removal literal, with
the same principal translates supplied by its actual hMove. -/
namespace BiranII.NativeChosenMovingPrimeIntersections
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open SchemeWeilDivisor TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u


theorem actual_native_chosen_moving_prime_intersections
    (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ p : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (p : X))]
    (hdim : topologicalKrullDim X ≤ 2) (M : SchemeWeilDivisor X) (hM : 0 ≤ M)
    (hMove : ∀ p : CodimensionOnePoint X, ∃ g : Additive X.functionFieldˣ,
      0 ≤ M + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g ∧
      (M + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) p = 0) :
    (∀ p : CodimensionOnePoint X,
      0 ≤ classIntersectionNumber k X
        (Scheme.CartierDivisor.weilToLineBundleClassHom X M).toMul
        (LineBundleClass.primeDivisorClass p)) ∧
    0 ≤ classIntersectionNumber k X
      (Scheme.CartierDivisor.weilToLineBundleClassHom X M).toMul
      (Scheme.CartierDivisor.weilToLineBundleClassHom X M).toMul := by
  classical
  let c := Scheme.CartierDivisor.weilToLineBundleClassHom X
  have hNef (p : CodimensionOnePoint X) :
      0 ≤ classIntersectionNumber k X (c M).toMul (LineBundleClass.primeDivisorClass p) := by
    obtain ⟨g,hE,hEp⟩ := hMove p
    let E := M + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g
    have heff : 0 ≤ E := hE
    have hp0 : E p = 0 := hEp
    have hc : c E = c M := by
      change c (M + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) = c M
      rw [map_add]
      change c M + Scheme.CartierDivisor.weilToLineBundleClassHom X
        ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) = c M
      rw [Scheme.CartierDivisor.weilToLineBundleClassHom_principalDivisor,add_zero]
    rw [← hc]
    change 0 ≤ classIntersectionNumber k X
      (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul
      (LineBundleClass.primeDivisorClass p)
    rw [classIntersectionNumber_weilToLineBundleClassHom_left k hdim]
    apply Finsupp.sum_nonneg
    intro q hq
    have hn : q ≠ p := by
      intro he
      subst q
      exact (Finsupp.mem_support_iff.mp hq) hp0
    exact mul_nonneg ((Finsupp.le_def.mp heff) q)
      (classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hdim hn)
  have hSq : 0 ≤ classIntersectionNumber k X (c M).toMul (c M).toMul := by
    change 0 ≤ classIntersectionNumber k X
      (Scheme.CartierDivisor.weilToLineBundleClassHom X M).toMul
      (Scheme.CartierDivisor.weilToLineBundleClassHom X M).toMul
    rw [classIntersectionNumber_weilToLineBundleClassHom_right k hdim]
    exact Finsupp.sum_nonneg fun p _ =>
      mul_nonneg ((Finsupp.le_def.mp hM) p) (hNef p)
  exact ⟨hNef,hSq⟩
end
end BiranII.NativeChosenMovingPrimeIntersections
