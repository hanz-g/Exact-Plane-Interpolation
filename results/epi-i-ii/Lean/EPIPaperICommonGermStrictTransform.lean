import EPIPaperICommonGermUnmarked

/-! The scheme-theoretic image of the lifted disk equals the strict transform. -/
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

theorem sep {v : Ten → K × K} (i : Function.Injective v) : Separated (coordsOf v) := separate i

variable (i : Function.Injective v) (p : MarkedMeet.Single v A B f s P) (t : AtPoint ρ P)

def liftPlain : SpecOf (PowerSeries S) ⟶ (outside (coordsOf v)).toScheme :=
  IsOpenImmersion.lift _ (plane ρ) (away i p t)

theorem lift_plain : liftPlain i p t ≫ (outside (coordsOf v)).ι = plane ρ :=
  IsOpenImmersion.lift_fac _ _ _

def surface : SpecOf (PowerSeries S) ⟶ Surface (coordsOf v) := liftPlain i p t ≫ plain _

theorem closed_section :
    centre S ≫ surface i p t = Spec.map (CommRingCat.ofHom (algebraMap K S)) ≫
      Crossing.sectionAt (sep i) p := by
  have l : centre S ≫ liftPlain i p t =
      Spec.map (CommRingCat.ofHom (algebraMap K S)) ≫ Crossing.inside (sep i) p := by
    apply (cancel_mono (outside (coordsOf v)).ι).mp
    rw [Category.assoc,lift_plain,Category.assoc,Crossing.inside_plane,plane_special t]
  rw [surface,Crossing.sectionAt,← Category.assoc,l,Category.assoc]

theorem strict_image [Infinite K] (h : Function.Injective ρ) (n : s ≠ 0) :
    (surface i p t).ker = FiberEquation.curve v s.totalDegree s := by
  have := plane_noetherian K
  rw [surface,Scheme.Hom.ker_comp,FiberEquation.curve,from_unmarked,Scheme.Hom.ker_comp,
    ker_fst_of_isClosedImmersion,ker_subschemeι,← plane_image h n,← lift_plain i p t,
    Scheme.Hom.ker_comp,comap_map_of_flat_of_mono]

end
end EPI.Incidence.Coble.TwoWeights.Branch
