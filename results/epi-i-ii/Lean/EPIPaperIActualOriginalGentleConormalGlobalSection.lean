import EPIPaperIActualOriginalGentleGenericConormalDegree
import EPIPaperIThicknessModified
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import Mathlib.RingTheory.Flat.Localization

/-! A nonzero section of the actual conormal on the same complete slow total, by flat geometric generic comparison and its actual degree. -/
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
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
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

theorem actual_original_gentle_conormal_global_section_nonzero
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0) :
    ∃ u : Γ((conormalBundle (actual_gentle_strict_cartier a h)).obj,⊤), u ≠ 0 := by
  obtain ⟨q,hq,hdeg⟩ := actual_original_gentle_generic_conormal_degree a h hμ d N hi hs he
  let D := gentleStrict V t
  let C := FiberEquation.curve v 6 s
  let M := conormalBundle (actual_gentle_strict_cartier a h)
  let L := (InvertibleSheaf.pullback q).obj M
  let _ : D.subscheme.Over (Spec (.of (PowerSeries K))) := ⟨baseMap D (diskMap V t)⟩
  have : IsProper (D.subscheme ↘ Spec (.of (PowerSeries K))) := (Thickness.subscheme_map d.slow).1
  have : CompactSpace D.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (D.subscheme ↘ Spec (.of (PowerSeries K)))
  have : QuasiSeparatedSpace D.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (D.subscheme ↘ Spec (.of (PowerSeries K)))
  have : IsProper (C.subscheme ↘ Spec (.of (Geometric K))) := hs.2
  have := LocallyOfFiniteType.isLocallyNoetherian (C.subscheme ↘ Spec (.of (Geometric K)))
  have hχ : eulerCharBelow (Geometric K) C.subscheme (InvertibleSheaf.trivial C.subscheme).obj 2 = 0 :=
    he.euler
  change L.eulerDegree (Geometric K) = 1 at hdeg
  rw [InvertibleSheaf.eulerDegree_def,hχ,eulerCharBelow_two] at hdeg
  have hpos : 0 < Module.finrank (Geometric K) (Cohomology L.obj 0) := by omega
  obtain ⟨w,hw⟩ := (finrank_cohomology_zero_pos_iff_of_isProper (Geometric K) L.obj).mp hpos
  have hMap : algebraMap (PowerSeries K) (Geometric K) = genericMap K :=
    IsScalarTower.algebraMap_eq (PowerSeries K) (Laurent K) (Geometric K)
  have : Module.Flat (PowerSeries K) (Geometric K) :=
    Module.Flat.trans (PowerSeries K) (Laurent K) (Geometric K)
  have hBase : IsPullback q (C.subscheme ↘ Spec (.of (Geometric K)))
      (D.subscheme ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (Geometric K)))) := by
    rw [hMap]
    exact hq
  let B := globalSectionsBaseChangeLinearEquiv hBase M.obj
    (bijective_cohomologyBaseChange_zero hBase M.obj)
  change Γ((Scheme.Modules.pullback q).obj M.obj,⊤) at w
  change ∃ u : Γ(M.obj,⊤), u ≠ 0
  by_contra hn
  have hz (u : Γ(M.obj,⊤)) : u = 0 := Classical.not_not.mp (fun hu => hn ⟨u,hu⟩)
  have hzero (z : Geometric K ⊗[PowerSeries K] Γ(M.obj,⊤)) : B z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul r u => rw [hz u,TensorProduct.tmul_zero,map_zero]
    | add x y hx hy => rw [map_add,hx,hy,add_zero]
  exact hw ((B.apply_symm_apply w).symm.trans (hzero (B.symm w)))

end
end EPI.Incidence.Coble.ActualSecondGeometry
