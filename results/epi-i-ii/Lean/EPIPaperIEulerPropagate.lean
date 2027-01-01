import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Morphisms.Flat.BaseStalk
import EPIPaperIEulerRanks

/-! Proper flat families propagate both Euler data and the bound on higher cohomology from the closed point. -/
namespace EPI.Incidence.Coble.CurveEuler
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
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

open EPI.Incidence.Coble.PlaneBase (ofRing)
open BiranII.NativeFormalTraitResidueBetti
open BiranII.NativeFlatFiberComparison (betti chi)
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
variable [IsProper (X ↘ Spec (.of R))]

variable [IsNoetherianRing R] [IsLocalRing R] [Flat (X ↘ Spec (.of R))]

theorem Ranks.propagate {L : InvertibleSheaf X} {a : ℤ}
    (v : Ranks L.obj (IsLocalRing.closedPoint R) a) (p : PrimeSpectrum R) :
    Ranks L.obj p a := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  have h := local_comparison L.obj
    (fun x => Module.Flat.trans R (X.presheaf.stalk x) _)
    (finite_cohomology_of_isProper R L.obj) p
  obtain ⟨z,e⟩ := compare_two L.obj _ _ v.1 h
  exact ⟨z,e.trans v.2⟩

end
end EPI.Incidence.Coble.CurveEuler
