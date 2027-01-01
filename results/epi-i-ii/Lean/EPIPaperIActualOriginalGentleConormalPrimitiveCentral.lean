import EPIPaperIActualOriginalGentleConormalPrimitiveSection
import EPIPaperIActualOriginalGentleBridgeConormalDegree
import EPIPaperIEulerSquare
import EPIPullVanishing

/-! The primitive total conormal section restricts nontrivially to the literal original gentle central schematic union, not an abstract alternate fibre. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict)
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle overClosed)
open EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry.Scheme.Modules
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

attribute [local instance] CurveEuler.groundOver
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentleJoin special)
open EPI.Incidence.Coble.Thickness (SmoothingData)

theorem actual_original_gentle_conormal_primitive_central
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2) :
    let j := inclusion (show gentleStrict V t ≤ gentleStrict V t ⊔ SpecialUnion.special V t from le_sup_left)
    let M := actualOriginalGentleConormalBundle a h
    ∃ u : Γ(M.obj,⊤), j.pullbackSections M.obj ⊤ u ≠ 0 := by
  intro j M
  let D := gentleStrict V t
  let p := baseMap D (diskMap V t)
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  let I := (pullback.fst p c).ker
  obtain ⟨u,hu⟩ := actual_original_gentle_conormal_primitive_section a h hμ d N hi hs he
  have : IsClosedImmersion c :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have hsq := CurveEuler.central_square (e := rfl) data.central D
  have hj : j.ker = c.ker.comap p :=
    ker_eq_comap_of_isPullback c hsq
  have hI : I = c.ker.comap p :=
    ker_eq_comap_of_isPullback c (IsPullback.of_hasPullback p c)
  have hker : j.ker ≤ I.subschemeι.ker :=
    (hj.trans hI.symm).le.trans I.ker_subschemeι.ge
  let l := IsClosedImmersion.lift j I.subschemeι hker
  have hl : l ≫ j = I.subschemeι := IsClosedImmersion.lift_fac _ _ _
  refine ⟨u,fun hzero => hu ?_⟩
  apply (Hartogs.comp_zero l j hl M.obj u).mp
  rw [hzero]
  exact (l.pullbackSections _ ⊤).map_zero

end
end EPI.Incidence.Coble.ActualSecondGeometry
