import EPIPaperICommonGermDominance

/-! The actual curve germ at the crossing and its base map. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}

open BlowBase (coordsOf)
variable {C : Realized K (strict v A)} {G : Realized K (strict v B)}
variable (i : Function.Injective v) (p : MarkedMeet.Single v A B f s P) (t : AtPoint ρ P)


open ProjCoordinates

theorem surface_base : surface i p t ≫ BlowCenter.family (coordsOf v) =
    Spec.map (CommRingCat.ofHom (algebraMap K (PowerSeries S))) := by
  rw [surface,BlowCenter.family,Category.assoc,← Category.assoc (plain _),plain_down,
    ← Category.assoc,lift_plain,plane,front,ProjectiveMarks.base,Category.assoc,
    inclusion_base,Copies.projection,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have e : (ρ.toRingHom.comp (res s).toRingHom).comp (algebraMap K (Bin K)) =
      algebraMap K (PowerSeries S) := RingHom.ext (fun x => by
    change ρ (res s (algebraMap K (Bin K) x)) = _
    rw [AlgHom.commutes,AlgHom.commutes])
  rw [e]

variable [IsAlgClosed K]

theorem through_other (a : Actual v A f) (b : Actual v B s)
    (u : C.ideal = FiberEquation.curve v A.1.toNat f)
    {g : SpecOf (PowerSeries S) ⟶ G.ideal.subscheme}
    (h : g ≫ G.ideal.subschemeι = surface i p t) :
    BinaryFrame.traceIdeal G C.ideal ≤ (centre S ≫ g).ker := by
  unfold BinaryFrame.traceIdeal
  rw [← le_map_iff_comap_le,← Scheme.Hom.ker_comp,Category.assoc,h]
  erw [closed_section i p t]
  refine le_trans ?_ (Scheme.Hom.le_ker_comp _ _)
  exact (show C.ideal ≤ Crossing.intersection v A B f s by rw [u]; exact le_sup_left).trans_eq
    (Crossing.ideal_eq (sep i) a b p)

omit [IsAlgClosed K] in
theorem on_curve [Infinite K] (b : Actual v B s) (u : Function.Injective ρ)
    (r : G.ideal = FiberEquation.curve v B.1.toNat s) [IsReduced G.ideal.subscheme] :
    ∃ g : SpecOf (PowerSeries S) ⟶ G.ideal.subscheme, g ≫ G.ideal.subschemeι = surface i p t ∧
      IsSchemeTheoreticallyDominant g := by
  have c : QuasiCompact (surface i p t) := by
    have := BlowCenter.noetherian (coordsOf v)
    infer_instance
  refine @reads_all _ _ G.ideal (surface i p t) c ?_ _
  refine (strict_image i p t u b.nz).trans ?_
  rw [r, ← b.degree,Int.toNat_natCast]

end
end EPI.Incidence.Coble.TwoWeights.Branch
