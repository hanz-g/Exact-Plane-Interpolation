import EPIPaperIActualOriginalGentleBridgeConormalDegree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import EPI.SeamProperSmooth

/-! On the two actual special components of the original gentle conormal,
a nonzero section on the old degree-one component has a literal rational
zero point; on the bridge of degree zero its zero ideal is the unit ideal. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal)
open EPI.Incidence.Coble.Thickness (diskMap)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
private theorem zero_rank_eq_degree {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [RelativeDimensionLE 1 (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (s : Γ(L.obj,⊤)) (hs : s ≠ 0) :
    (L.eulerDegree K) =
      ((L.zeroIdealSheaf s).subschemeι ≫ X ↘ Spec (.of K)).finrank (default : Spec (.of K)) := by
  let I := L.zeroIdealSheaf s
  let hI := L.isEffectiveCartier_zeroIdealSheaf hs
  have : IsFinite (I.subschemeι ≫ X ↘ Spec (.of K)) := hI.isFinite_subschemeι_comp
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 0
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 1
  have hd := hI.eulerDegree_inv_mk_toInvertibleSheaf K I (default : Spec (.of K))
  rw [L.mk_toInvertibleSheaf_zeroIdealSheaf hs,inv_inv,LineBundleClass.eulerDegree_mk] at hd
  exact hd

variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}

theorem actual_original_gentle_old_section_zero_is_rational_point (o : Old a h)
    (u : Γ(((InvertibleSheaf.pullback (actualOriginalGentleOldComponent o)).obj
      (actualOriginalGentleConormalBundle a h)).obj,⊤))
    (hu : u ≠ 0) :
    IsIso ((((InvertibleSheaf.pullback (actualOriginalGentleOldComponent o)).obj
      (actualOriginalGentleConormalBundle a h)).zeroIdealSheaf u).subschemeι ≫
      ProjCoordinates.ground K 1) := by
  let P := ProjCoordinates.space K 1
  let _ : P.Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
  let L := (InvertibleSheaf.pullback (actualOriginalGentleOldComponent o)).obj
    (actualOriginalGentleConormalBundle a h)
  let I := L.zeroIdealSheaf u
  have : IsIntegral (LineScheme.line K) := LineScheme.integral K
  have : IsIntegral P := IsIntegral.of_isIso (ProjCoordinates.canonical K)
  have : IsProper (P ↘ Spec (.of K)) := ProjCoordinates.proper K 1
  have : SmoothOfRelativeDimension 1 (P ↘ Spec (.of K)) := ProperBridge.smooth_space K 1
  have := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of K))
  have hI := L.isEffectiveCartier_zeroIdealSheaf hu
  have : IsFinite (I.subschemeι ≫ P ↘ Spec (.of K)) := hI.isFinite_subschemeι_comp
  have hd : L.eulerDegree K = 1 := actual_original_gentle_old_conormal_degree o
  have hr : L.eulerDegree K = ((I.subschemeι ≫ P ↘ Spec (.of K)).finrank
      (default : Spec (.of K)) : ℤ) := zero_rank_eq_degree (K := K) L u hu
  have hRank : (I.subschemeι ≫ P ↘ Spec (.of K)).finrank (default : Spec (.of K)) = 1 :=
    Int.ofNat.inj (hr.symm.trans hd)
  change IsIso (I.subschemeι ≫ P ↘ Spec (.of K))
  exact (Scheme.Hom.isIso_iff_finrank_eq_one _ (default : Spec (.of K))).mpr hRank

variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

theorem actual_original_gentle_bridge_section_zero_ideal_top
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (c : Thickness.Family (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t))
    (u : Γ(((InvertibleSheaf.pullback (actualOriginalGentleBridgeComponent g)).obj
      (actualOriginalGentleConormalBundle a h)).obj,⊤)) (hu : u ≠ 0) :
    ((InvertibleSheaf.pullback (actualOriginalGentleBridgeComponent g)).obj
      (actualOriginalGentleConormalBundle a h)).zeroIdealSheaf u = ⊤ := by
  let C := (FiberEquation.center V).subscheme
  let _ : C.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
  let L := (InvertibleSheaf.pullback (actualOriginalGentleBridgeComponent g)).obj
    (actualOriginalGentleConormalBundle a h)
  let I := L.zeroIdealSheaf u
  have : IsIntegral C := IntegralFiber.integral_center a
  have : IsProper (C ↘ Spec (.of K)) := SmoothFiber.center_proper V
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of K)) := SmoothFiber.center_smooth a
  have hI := L.isEffectiveCartier_zeroIdealSheaf hu
  have : IsFinite (I.subschemeι ≫ C ↘ Spec (.of K)) := hI.isFinite_subschemeι_comp
  have hd : L.eulerDegree K = 0 := actual_original_gentle_bridge_conormal_degree o m g c
  have hr : L.eulerDegree K = ((I.subschemeι ≫ C ↘ Spec (.of K)).finrank
      (default : Spec (.of K)) : ℤ) := zero_rank_eq_degree (K := K) L u hu
  have hz : (I.subschemeι ≫ C ↘ Spec (.of K)).finrank (default : Spec (.of K)) = 0 :=
    Int.ofNat.inj (hr.symm.trans hd)
  have hNot := (Scheme.Hom.finrank_eq_zero_iff_notMem_range
    (I.subschemeι ≫ C ↘ Spec (.of K)) (default : Spec (.of K))).mp hz
  have hEmpty : IsEmpty I.subscheme := ⟨fun x => hNot ⟨x,Subsingleton.elim _ _⟩⟩
  exact I.ker_subschemeι.symm.trans ((Scheme.Hom.ker_eq_top_iff_isEmpty I.subschemeι).mpr hEmpty)

end
end EPI.Incidence.Coble.ActualSecondGeometry
