import EPIAlphaOriginalSameFamilySecondSeam
import TauCeti.AlgebraicGeometry.Blowup.Flat
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Basic

/-! Blow up each of the two actual relative curves at the pullback of the same sextic. Both strict transforms are flat and proper over the fixed disk. -/
namespace EPI.Incidence.Coble.ModifiedFamily
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

section General
variable {X : Scheme.{u}} {R : Type u} [CommRing R]

abbrev modified (I D : X.IdealSheafData) := I.blowupMap D.subschemeι

abbrev structureMap (I D : X.IdealSheafData) (π : X ⟶ SpecOf R) :=
  (I.comap D.subschemeι).blowupToBase ≫ D.subschemeι ≫ π

structure Model (I D : X.IdealSheafData) (π : X ⟶ SpecOf R) : Prop where
  closed : IsClosedImmersion (modified I D)
  strict : (modified I D).ker =
    (Scheme.Opens.ι ((pullback.fst D.subschemeι I.blowupToBase ≫ D.subschemeι) ⁻¹ᵁ
        I.support.compl) ≫ pullback.snd D.subschemeι I.blowupToBase).ker
  commutes : modified I D ≫ I.blowupToBase ≫ π = structureMap I D π
  proper : IsProper (structureMap I D π)
  flat : Flat (structureMap I D π)

theorem model [IsDomain R] [IsBezout R] [IsLocallyNoetherian X] (I D : X.IdealSheafData)
    (π : X ⟶ SpecOf R) (p : IsProper (D.subschemeι ≫ π)) (l : Flat (D.subschemeι ≫ π)) :
    Model I D π := by
  have := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  refine ⟨I.isClosedImmersion_blowupMap _,I.ker_blowupMap _,?_,?_,
    (I.comap D.subschemeι).flat_blowupToBase_comp (D.subschemeι ≫ π)⟩
  · rw [modified,← Category.assoc,I.blowupMap_blowupToBase,Category.assoc]
  unfold structureMap
  infer_instance
end General

theorem actual (a : FiberEquation.Complete V W) (t : central e ⟶ Surface W) :
    Model (alphaActualSecondCenter V t) (fastIdeal V W) (family W) ∧
    Model (alphaActualSecondCenter V t) (slowIdeal V W) (family W) := by
  have := BlowCenter.noetherian W
  obtain ⟨l,r⟩ := RelativeCurve.flat_pair a.family
  exact ⟨model _ _ _ a.family.fast_proper l,model _ _ _ a.family.slow_proper r⟩

end
end EPI.Incidence.Coble.ModifiedFamily
