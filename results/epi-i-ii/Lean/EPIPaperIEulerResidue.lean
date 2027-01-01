import BiranIINativeFormalTraitResidueBetti
import BiranIINativeFlatFiberComparison
import EPIPaperIEulerCentral

/-! Read the actual curve over any extension of a residue field by the Cartesian square alone. -/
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

theorem residue_rank [Y.Over (Spec (.of K))] {g : Y ⟶ X}
    (p : PrimeSpectrum R) (σ : p.asIdeal.ResidueField →+* K)
    {φ : R →+* K} (w : σ.comp (algebraMap R p.asIdeal.ResidueField) = φ)
    (h : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of R)) (ofRing φ)) (n : ℕ) :
    Module.finrank K (Cohomology (O Y) n) = betti (O X) p n := by
  let b := X ↘ Spec (.of R)
  let c := ofRing (algebraMap R p.asIdeal.ResidueField)
  let t := Y ↘ Spec (.of K)
  have m : ofRing φ = ofRing σ ≫ c := by
    rw [← w,ofRing,ofRing,CommRingCat.ofHom_comp,Spec.map_comp]
  let l : Y ⟶ pullback b c := pullback.lift g (t ≫ ofRing σ) (by
    rw [Category.assoc,← m]
    exact h.w)
  have u : IsPullback (l ≫ pullback.fst b c) t b (ofRing σ ≫ c) := by
    rw [← m,pullback.lift_fst]
    exact h
  have v : IsPullback l t (pullback.snd b c) (ofRing σ) :=
    u.of_right (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback b c)
  let : Algebra p.asIdeal.ResidueField K := σ.toAlgebra
  have : IsProper b := inferInstanceAs (IsProper (X ↘ Spec (.of R)))
  have : CompactSpace (pullback b c : Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd b c)
  have : QuasiSeparatedSpace (pullback b c : Scheme.{u}) := quasiSeparatedSpace_of_quasiSeparated (pullback.snd b c)
  refine (finrank_cohomology_trivial_eq_of_isPullback (k:=p.asIdeal.ResidueField) (K:=K)
      (g:=l) v n).trans ?_
  exact (finrank_cohomology_congr p.asIdeal.ResidueField
      (InvertibleSheaf.pullbackTrivialObjIso (pullback.fst b c)) n).symm

end
end EPI.Incidence.Coble.CurveEuler
