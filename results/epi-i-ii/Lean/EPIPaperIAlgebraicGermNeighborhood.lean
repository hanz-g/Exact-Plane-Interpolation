import EPIPaperIAlgebraicGermSeparateOpen

/-! An open neighborhood in the original affine scheme, smooth and of finite type, carrying the prescribed ten separated sections. -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image hiding pull
open EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom)
open EPI.Incidence.Coble.LineScheme (pull opposite)
open EPI.Incidence.Coble.FiberEquation (oldLine)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.MarkLine (Points)

variable {A B : Type u} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f} {V : Cover T s}
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K} {W : Ten → Fin 2 → PowerSeries K}
open EPI.Incidence.Coble.CenterMeet
attribute [local instance] RingHom.ker_isPrime

open EPI.Incidence.Coble.MarkedSmooth (Local)
open EPI.Incidence.Implicit
variable {β : Type} {x : Input → K} {G : β → Expression Input}
variable {ρ : RingAt G x →+* K} {σ : Local ρ →+* PowerSeries K}

def Neighborhood (K : Type u) [Field K] [Algebra K A] (π : A →+* B) (Z : Ten → Fin 2 → A) :
    Prop :=
  ∃ (D : Type u) (_ : CommRing D) (_ : Algebra K D) (r : A →ₐ[K] D) (q : D →+* B),
    Algebra.Smooth K D ∧ Algebra.FiniteType K D ∧
    IsOpenImmersion (Spec.map (CommRingCat.ofHom r.toRingHom)) ∧
    q.comp r.toRingHom = π ∧ Separated (PlaneBase.change r.toRingHom Z)

theorem neighborhood [Algebra K A] [Algebra.Smooth K A]
    (π : A →+* B) {Z : Ten → Fin 2 → A} (d : Separated (PlaneBase.change π Z)) :
    Neighborhood K π Z := by
  obtain ⟨g,p,c⟩ := open_marks π d
  let D := Localization.Away g
  have a := Algebra.Smooth.comp K A D
  let r := IsScalarTower.toAlgHom K A D
  let q : D →+* B := IsLocalization.Away.lift g p
  refine ⟨D,inferInstance,inferInstance,r,q,a,inferInstance,?_,
    IsLocalization.Away.lift_comp g p,c⟩
  exact (inferInstance : IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))))

theorem around [Algebra K A] [Algebra.FiniteType K A] (ρ : A →+* K)
    (s : Algebra.IsSmoothAt K (RingHom.ker ρ))
    {Z : Ten → Fin 2 → A} (d : Separated (PlaneBase.change (algebraMap A (Local ρ)) Z)) :
    Neighborhood K (algebraMap A (Local ρ)) Z := by
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f,e,h⟩ := Algebra.IsSmoothAt.exists_notMem_smooth K (RingHom.ker ρ)
  let j := IsScalarTower.toAlgHom K A (Localization.Away f)
  have u := (IsLocalization.AtPrime.isUnit_to_map_iff (Local ρ) (RingHom.ker ρ) f).mpr e
  let π : Localization.Away f →+* Local ρ := IsLocalization.Away.lift f u
  have m : π.comp j.toRingHom = algebraMap A (Local ρ) := IsLocalization.Away.lift_comp f u
  have t : Separated (PlaneBase.change π (PlaneBase.change j.toRingHom Z)) := by
    change Separated (PlaneBase.change (π.comp j.toRingHom) Z)
    rw [m]
    exact d
  obtain ⟨D,r,b,i,q,c,l,o,p,a⟩ := neighborhood (K:=K) π t
  refine ⟨D,r,b,i.comp j,q,c,l,?_,?_,a⟩
  · have z : IsOpenImmersion (Spec.map (CommRingCat.ofHom j.toRingHom)) :=
      (inferInstance : IsOpenImmersion
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))))
    change IsOpenImmersion (Spec.map
      (CommRingCat.ofHom j.toRingHom ≫ CommRingCat.ofHom i.toRingHom))
    rw [Spec.map_comp]
    infer_instance
  change (q.comp i.toRingHom).comp j.toRingHom = _
  rw [p,m]

end
end EPI.Incidence.Coble.AlgebraicGerm
