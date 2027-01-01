import EPIPaperIActualOriginalGentleConormalGenericInjective
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-! The actual zero scheme of a nonzero total conormal section has a literal degree-one geometric generic fibre, a rational point of the same original smooth slow curve. -/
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

theorem actual_original_gentle_conormal_zero_geometric_fibre
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (z : Γ((actualOriginalGentleConormalBundle a h).obj,⊤)) (hz : z ≠ 0) :
    let M := actualOriginalGentleConormalBundle a h
    let I := M.zeroIdealSheaf z
    ∃ q : (FiberEquation.curve v 6 s).subscheme ⟶ (gentleStrict V t).subscheme,
      IsPullback q (curveMap v 6 s) (baseMap (gentleStrict V t) (diskMap V t))
        (PlaneBase.ofRing (genericMap K)) ∧
      IsIntegral (gentleStrict V t).subscheme ∧
      IsIso ((I.comap q).subschemeι ≫ curveMap v 6 s) := by
  intro M I
  obtain ⟨q,hq,hIntegral,_,hdeg,hInj⟩ :=
    actual_original_gentle_conormal_generic_injective a h hμ d N hi hs he data
  let C := (FiberEquation.curve v 6 s).subscheme
  let L := (InvertibleSheaf.pullback q).obj M
  let w := q.pullbackSections M.obj ⊤ z
  have hw : w ≠ 0 := fun h₀ => hz (hInj (h₀.trans ((q.pullbackSections M.obj ⊤).map_zero).symm))
  have : IsIntegral C := hi.2
  have : IsProper (C ↘ Spec (.of (Geometric K))) := hs.2
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of (Geometric K))) := hs.1
  have := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of (Geometric K)))
  have := finite_cohomology_of_isProper (Geometric K) (InvertibleSheaf.trivial C).obj 0
  have := finite_cohomology_of_isProper (Geometric K) (InvertibleSheaf.trivial C).obj 1
  let J := L.zeroIdealSheaf w
  let hJ := L.isEffectiveCartier_zeroIdealSheaf hw
  have : IsFinite (J.subschemeι ≫ C ↘ Spec (.of (Geometric K))) := hJ.isFinite_subschemeι_comp
  have hd := hJ.eulerDegree_inv_mk_toInvertibleSheaf (Geometric K) J
    (default : Spec (.of (Geometric K)))
  have hd' : L.eulerDegree (Geometric K) =
      ((J.subschemeι ≫ C ↘ Spec (.of (Geometric K))).finrank
      (default : Spec (.of (Geometric K))) : ℤ) := by
    rw [L.mk_toInvertibleSheaf_zeroIdealSheaf hw,inv_inv,LineBundleClass.eulerDegree_mk] at hd
    exact hd
  have hr : (J.subschemeι ≫ C ↘ Spec (.of (Geometric K))).finrank
      (default : Spec (.of (Geometric K))) = 1 := Int.ofNat.inj (hd'.symm.trans hdeg)
  have : LocallyOfFinitePresentation (J.subschemeι ≫ C ↘ Spec (.of (Geometric K))) :=
    TauCeti.locallyOfFinitePresentation_subschemeι_comp_of_isEffectiveCartier hJ
  have hIso₀ : IsIso (J.subschemeι ≫ C ↘ Spec (.of (Geometric K))) :=
    (Scheme.Hom.isIso_iff_finrank_eq_one (J.subschemeι ≫ C ↘ Spec (.of (Geometric K)))
      (default : Spec (.of (Geometric K)))).mpr hr
  have hIso : IsIso (J.subschemeι ≫ curveMap v 6 s) := hIso₀
  have hJ' : J = I.comap q := M.zeroIdealSheaf_pullbackSections q z
  refine ⟨q,hq,hIntegral,?_⟩
  rw [← hJ']
  exact hIso

end
end EPI.Incidence.Coble.ActualSecondGeometry
