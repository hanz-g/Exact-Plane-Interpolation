import EPI.SeamRadialChartTranslation

/-! Each marked window upstairs is also an open subspace of the single coordinate blowup. -/
namespace EPI.Incidence.Coble.RadialChart
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open TauCeti.AlgebraicGeometry
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
abbrev Model (R : Type u) [CommRing R] := (sheaf (origin R)).blowup

abbrev project (R : Type u) [CommRing R] : Model R ⟶ SpecOf (Polys R) :=
  (sheaf (origin R)).blowupToBase

variable (L : ProjectiveMarks.Window W j)

def centered : SpecOf (ProjectiveMarks.LocalRing L) ⟶ SpecOf (Polys R) :=
  basic L ≫ (move (W j)).inv

instance centered_open : IsOpenImmersion (centered L) := by unfold centered;infer_instance

theorem centered_move : centered L ≫ (move (W j)).hom = basic L := by
  rw [centered,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem centered_ideal :
    sheaf (radialIdeal L) = (sheaf (origin R)).comap (centered L) := by
  rw [centered,comap_comp,move_sheaf,basic,pull_spec]
  rfl

def compare : Above L ⟶ Model R := place _ _ _ (centered_ideal L)

theorem compare_square : IsPullback (contract (radialIdeal L)) (compare L)
    (centered L) (project R) := BlowCenter.square _ _ _ (centered_ideal L)

instance compare_open : IsOpenImmersion (compare L) := open_of_square (compare_square L)

theorem compare_over :
    compare L ≫ project R ≫ (move (W j)).hom = contract (radialIdeal L) ≫ basic L := by
  rw [← Category.assoc,← (compare_square L).w,Category.assoc,centered_move]

theorem compare_range (x : Model R) :
    x ∈ Set.range (compare L) ↔ (move (W j)).hom (project R x) ∈ (basic L).opensRange := by
  rw [over_range (compare_square L),Set.mem_preimage]
  constructor
  · rintro ⟨z,e⟩
    refine ⟨z,?_⟩
    rw [← e,← Scheme.Hom.comp_apply,centered_move]
  rintro ⟨z,e⟩
  refine ⟨z,(move (W j)).hom.homeomorph.injective ?_⟩
  change (move (W j)).hom (centered L z) = _
  rw [← Scheme.Hom.comp_apply,centered_move,e]
  rfl

end
end EPI.Incidence.Coble.RadialChart
