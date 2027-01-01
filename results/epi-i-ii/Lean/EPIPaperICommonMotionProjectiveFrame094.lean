import EPIPaperICommonMotionOneFamily094
import EPIPaperICommonNormalDirectionsFrame094
import EPIPaperICommonMotionProjectiveFields094

/-! I 2.6. Realize the four prescribed frame velocities on the exceptional curves. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}
open EPI.Incidence.NormalDirections
open TauCeti.AlgebraicGeometry
open TauCeti.SymmetricAlgebra
open EPI.Incidence.NormalDirections.Frame

section
/-! Paper I, Proposition 2.6. Adjust the four marked points by one infinitesimal projectivity. -/
variable {K : Type u} [Field K] {ι : Type*} (p : ι → Fin 3 → K)
  (F : Frame.Marking K p)

def fieldVelocity (D : Module.End K (Fin 3 → K)) : ι → Fin 2 → K :=
  fun i k => D (p i) k.succ - p i k.succ * D (p i) 0

/-- Given arbitrary ordered affine velocities, remove the projective
part using the four marked points of this very configuration. -/
theorem fix_frame (hp : ∀ i, p i 0 = 1) (c : ι → Fin 2 → K) :
    ∃ D, fixes K F.indices (c - fieldVelocity p D) := by
  let v : ι → Fin 3 → K := fun i => Fin.cases 0 (c i)
  let q : Frame.Motions K p := fun i => (K ∙ p i).mkQ (v i)
  obtain ⟨D,hD⟩ := Frame.arbitrary_frame_motion F (F.restrict q)
  refine ⟨D,fun j => ?_⟩
  let i := F.indices j
  have h : (K ∙ p i).mkQ (D (p i)) = (K ∙ p i).mkQ (v i) := congrFun hD j
  have g : D (p i) - v i ∈ K ∙ p i := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (K ∙ p i).mkQ (D (p i) - v i) = _
    rw [map_sub,h,sub_self]
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp g
  have e := congrFun ha 0
  change a * p i 0 = D (p i) 0 - 0 at e
  rw [hp,mul_one,sub_zero] at e
  funext k
  have f := congrFun ha k.succ
  change a * p i k.succ = D (p i) k.succ - c i k at f
  change c i k - (D (p i) k.succ - p i k.succ * D (p i) 0) = 0
  rw [← e,mul_comm (p i _),f,sub_sub_cancel,sub_self]
end

section
/-! Paper I, Proposition 2.6. Restrict the same ambient field to the ordered exceptional axes. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  (π : X ⟶ Y) [π.IsOver (Spec (.of K))]
  {ι : Type*} (E : ι → X.IdealSheafData) (i : ι) (y : (E i).subscheme)

def targetValue : Y.presheaf.stalk (π ((E i).subschemeι y)) →+*
    (E i).subscheme.presheaf.stalk y :=
  ((E i).subschemeι.stalkMap y).hom.comp (π.stalkMap ((E i).subschemeι y)).hom

theorem targetValue_scalar (c : K) :
    targetValue π E i y (algebraMap K _ c) = algebraMap K _ c := by
  exact (congrArg ((E i).subschemeι.stalkMap y)
    (Scheme.Hom.stalkMap_algebraMap K π ((E i).subschemeι y) c)).trans
    (Scheme.Hom.stalkMap_algebraMap K (E i).subschemeι y c)

variable [HasBiproduct (slots E)] [(baseForms K π).IsFinitePresentation]
  [∀ l, ((Scheme.Modules.pullback (E l).subschemeι).obj (baseForms K π)).IsFinitePresentation]
  (a : axesOn E (baseForms K π))

omit [X.Over (Spec (.of K))] [π.IsOver (Spec (.of K))] in
theorem sample_restricted
    (f : Y.relativeDifferentials K ⟶ unitLine Y)
    (k : Fin 2) (w : Y.presheaf.stalk (π ((E i).subschemeι y)))
    (axis : (a (i,k)).stalkₗ y (unitStalkLinearEquiv y 1) =
      pullGerm (E i).subschemeι y _ (downForm K π _ w)) :
    slotValue E (i,k) y
      ((asField (backField π f) ≫ sample E a).stalkₗ ((E i).subschemeι y)
        (unitStalkLinearEquiv _ 1)) =
      targetValue π E i y (atGerm f _ (infinitesimal _ K w)) := by
  let x := (E i).subschemeι y
  let z := unitStalkLinearEquiv x 1
  refine (congrArg (slotValue E (i,k) y) (LinearMap.congr_fun
    (Hom.stalkₗ_comp (asField (backField π f)) (sample E a) x) z)).trans ?_
  refine (sample_value E a (i,k) y _ (downForm K π x w) axis).trans ?_
  exact congrArg ((E i).subschemeι.stalkMap y)
    ((asField_value (backField π f) x (downForm K π x w)).trans
      (atGerm_back π f x (infinitesimal (π x) K w)))
end

section
/-! Paper I, Proposition 2.6. Adjust all four marked points by a single global vector field. -/
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
  (B : Module.Basis (Fin 3) K V) [X.Over (Spec (.of K))]
variable (π : X ⟶ Proj (homogeneousSubmodule K V)) [π.IsOver (Spec (.of K))]
  {ι : Type*} (E : ι → X.IdealSheafData) (a : axesOn E (baseForms K π))
  (p : ι → Fin 3 → K)

/-- A single affine plane containing the marked centres, with
homogeneous representatives normalized by the zeroth coordinate.
The specified axes are the differentials of the two affine ratios. -/
structure AffineCentres : Prop where
  normalized : ∀ i, p i 0 = 1
  at_point : ∀ (i : ι) (y : (E i).subscheme),
    let x := (E i).subschemeι y
    ∃ h : π x ∈ chart B 0,
      (∀ j, targetValue π E i y (ratioGerm B 0 j (π x) h) =
        algebraMap K ((E i).subscheme.presheaf.stalk y) (p i j)) ∧
      ∀ k : Fin 2, (a (i,k)).stalkₗ y (unitStalkLinearEquiv y 1) =
        pullGerm (E i).subschemeι y _ (downForm K π x (ratioGerm B 0 k.succ (π x) h))

variable [HasBiproduct (slots E)] [(baseForms K π).IsFinitePresentation]
  [∀ i, ((Scheme.Modules.pullback (E i).subschemeι).obj (baseForms K π)).IsFinitePresentation]
  (A : AffineCentres B π E a p)

include A in
theorem matrix_velocity (D : Module.End K (Fin 3 → K)) :
    hasVelocity K E (asField (backField π (matrixField B D)) ≫ sample E a)
      (fieldVelocity p D) := by
  intro i k y
  obtain ⟨h,hp,ha⟩ := A.at_point i y
  let x := (E i).subschemeι y
  refine (sample_restricted K π E i y a (matrixField B D) k
    (ratioGerm B 0 k.succ (π x) h) (ha k)).trans ?_
  exact matrixField_value B D 0 k.succ (π x) h (targetValue π E i y)
    (targetValue_scalar K π E i y) (p i) hp

include A in
theorem adjust_frame (F : Frame.Marking K p) :
    frameFields K E a F.indices := by
  intro c
  obtain ⟨D,h⟩ := fix_frame p F A.normalized c
  exact ⟨_,_,matrix_velocity B π E a p A D,h⟩
end

end
end EPI.Incidence.PlaneMotion
