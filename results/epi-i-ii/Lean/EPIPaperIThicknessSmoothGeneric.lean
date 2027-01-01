import TauCeti.AlgebraicGeometry.Fibers
import EPIPaperIThicknessAtNode

/-! Regular total spaces over the disk have smooth geometric generic fibres in characteristic zero. -/
namespace EPI.Incidence.Coble.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
variable {I J : X.IdealSheafData} {x : X}
open EPI.Incidence.Coble.TwoBranches
open IsLocalRing
open scoped nonZeroDivisors
variable {D O E : X.IdealSheafData}

open EPI.Incidence.Coble.Hypersurface (principal)
variable {p : X ⟶ SpecOf (PowerSeries K)}

open EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.PlaneBase (ofRing)

attribute [local instance 2100] Field.toCommRing

abbrev generic (K : Type u) [Field K] :=
  ofRing (R:=PowerSeries K) (S:=Laurent K) (algebraMap (PowerSeries K) (Laurent K))

theorem laurent_smooth [CharZero K] (p : X ⟶ SpecOf (PowerSeries K))
    [LocallyOfFiniteType p] [TauCeti.AlgebraicGeometry.IsRegular X] :
    Smooth (pullback.snd p (generic K)) := by
  have : CharZero (Laurent K) := by
    let f : K →+* Laurent K := (algebraMap (PowerSeries K) (Laurent K)).comp PowerSeries.C
    exact ⟨fun _ _ h => Nat.cast_injective (R:=K) (f.injective (by simpa only [map_natCast] using h))⟩
  have : IsOpenImmersion (generic K) :=
    TauCeti.isOpenImmersion_Spec_map_fractionRing _ _
  have := TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion (pullback.fst p (generic K))
  exact (pullback.snd p (generic K)).smooth_iff_isRegularLocalRing_closedPoints.mpr
    (fun _ _ => inferInstance)

theorem smooth_geometric [CharZero K] [LocallyOfFiniteType p]
    [TauCeti.AlgebraicGeometry.IsRegular X] {g : Y ⟶ X} {b : Y ⟶ SpecOf (Geometric K)}
    (q : IsPullback g b p (ofRing (genericMap K))) : Smooth b := by
  have e : ofRing (genericMap K) =
      ofRing (R:=Laurent K) (S:=Geometric K) (algebraMap (Laurent K) (Geometric K)) ≫ generic K := by
    rw [generic,ofRing,ofRing,ofRing,← Spec.map_comp,← CommRingCat.ofHom_comp]
    rfl
  rw [e] at q
  exact MorphismProperty.of_isPullback (P:=@Smooth)
    (q.of_right' (IsPullback.of_hasPullback p (generic K))) (laurent_smooth p)

end
end EPI.Incidence.Coble.Thickness
