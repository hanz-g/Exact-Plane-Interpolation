import EPIEmbeddedSplitting

/-! The kernel of the actual cohomology restriction, without any
acyclicity assumption. Only the equation on the centre and the
comparison of the two ends are used. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Z : Scheme.{u}} (g : Z ⟶ X) [IsClosedImmersion g]
  {B A U : X.Modules} {N : Z.Modules}
  (p : B ⟶ A) [Epi p] (e : (pullback g).obj B ≅ N)
  (r : (pullback g).obj A ⟶ N) (h : (pullback g).map p ≫ r = e.hom)

include h in
theorem restricted_zero (q : A ⟶ nativePushPullLine g B)
    (hq : p ≫ q = nativePushPullLineUnit g B) (n : ℕ) (x : Cohomology A n) :
    cohomologyMap r n (g.cohomologyPullback A n x) = 0 ↔ cohomologyMap q n x = 0 := by
  have a := adjoint_equation g p q hq e r h
  have k : Function.Injective (cohomologyMap e.hom n) :=
    (cohomologyAddEquivOfIso e n).injective
  have z : cohomologyMap e.hom n (direct g _ n (cohomologyMap q n x)) =
      cohomologyMap r n (g.cohomologyPullback A n x) := by
    refine (congrArg (cohomologyMap e.hom n) (adjoint_restriction g q n x)).trans ?_
    refine (Hmap_comp _ e.hom n _).symm.trans ?_
    exact congrArg (fun t => cohomologyMap t n (g.cohomologyPullback _ n x)) a
  rw [← z]
  exact (map_eq_zero_iff _ k).trans (map_eq_zero_iff _ (direct_bijective g _ n).injective)

include h in
theorem restriction_kernel (b : U ⟶ A) (q : A ⟶ nativePushPullLine g.ker.subschemeι B)
    (hq : p ≫ q = nativePushPullLineUnit g.ker.subschemeι B)
    (w : b ≫ q = 0) (k : (ShortComplex.mk b q w).ShortExact) (n : ℕ) (x : Cohomology A n) :
    cohomologyMap r n (g.cohomologyPullback A n x) = 0 ↔
      ∃ u : Cohomology U n, cohomologyMap b n u = x := by
  obtain ⟨a,ha⟩ := Thickening.change_source g g.ker.subschemeι (asIso g.toImage)
    (Scheme.Hom.toImage_imageι g) B
  have w' : p ≫ q ≫ a.inv = nativePushPullLineUnit g B := by
    rw [← Category.assoc,hq,← ha,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  refine (restricted_zero g p e r h (q ≫ a.inv) w' n x).trans ?_
  rw [Hmap_comp]
  have j : Function.Injective (cohomologyMap a.inv n) :=
    (cohomologyAddEquivOfIso a n).symm.injective
  exact (map_eq_zero_iff _ j).trans (exact_cohomologyMap_cohomologyMap k n x)

end
end EPI.ExtRow
