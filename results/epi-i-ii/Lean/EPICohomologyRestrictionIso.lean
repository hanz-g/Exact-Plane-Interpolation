import EPIClosedDirectIso

/-! Test the specific restriction map by its adjoint. In particular
an arbitrary comparison of two finite-dimensional groups is not needed. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Z : Scheme.{u}} (g : Z ⟶ X) {B A : X.Modules} {N : Z.Modules}

theorem adjoint_restriction (q : A ⟶ (pushforward g).obj N)
    (n : ℕ) (x : Cohomology A n) :
    direct g N n (cohomologyMap q n x) =
      cohomologyMap (((pullbackPushforwardAdjunction g).homEquiv A N).symm q) n
        (g.cohomologyPullback A n x) := by
  let c := (pullbackPushforwardAdjunction g).counit.app N
  exact (congrArg (cohomologyMap c n) (g.cohomologyPullback_cohomologyMap q n x)).trans
    (Hmap_comp ((pullback g).map q) c n _).symm

theorem adjoint_equation (p : B ⟶ A) [Epi p]
    (q : A ⟶ nativePushPullLine g B) (hq : p ≫ q = nativePushPullLineUnit g B)
    (e : (pullback g).obj B ≅ N) (r : (pullback g).obj A ⟶ N)
    (h : (pullback g).map p ≫ r = e.hom) :
    ((pullbackPushforwardAdjunction g).homEquiv A _).symm q ≫ e.hom = r := by
  apply (cancel_epi ((pullback g).map p)).mp
  rw [← Category.assoc,Adjunction.homEquiv_symm_apply,← Functor.map_comp_assoc,hq,h]
  exact (pullbackPushforwardAdjunction g).left_triangle_components_assoc B _

theorem restrict_bij [IsClosedImmersion g] (p : B ⟶ A) [Epi p]
    (q : A ⟶ nativePushPullLine g B) (hq : p ≫ q = nativePushPullLineUnit g B)
    (e : (pullback g).obj B ≅ N) (r : (pullback g).obj A ⟶ N)
    (h : (pullback g).map p ≫ r = e.hom)
    (n : ℕ) (b : Function.Bijective (cohomologyMap q n)) :
    Function.Bijective (fun x => cohomologyMap r n (g.cohomologyPullback A n x)) := by
  have a := adjoint_equation g p q hq e r h
  have k : Function.Bijective (cohomologyMap e.hom n) :=
    (cohomologyAddEquivOfIso e n).bijective
  refine Eq.mp (congrArg Function.Bijective (funext ?_)) (k.comp ((direct_bijective g _ n).comp b))
  intro x
  refine (congrArg (cohomologyMap e.hom n) (adjoint_restriction g q n x)).trans ?_
  refine (Hmap_comp _ e.hom n _).symm.trans ?_
  exact congrArg (fun t => cohomologyMap t n (g.cohomologyPullback _ n x)) a

end
end EPI.ExtRow
