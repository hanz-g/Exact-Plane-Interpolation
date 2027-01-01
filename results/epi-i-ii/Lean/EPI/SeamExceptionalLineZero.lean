import EPI.SeamExceptionalLineCut

/-! The separator is identically one on the entire axis, so localization removes no slope over any base point. -/
namespace EPI.Incidence.Coble.ExceptionalLine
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
open EPI.Incidence.Coble.RadialChart
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
variable (L : ProjectiveMarks.Window W j) (i : Fin 2)
def zeroLine (R : Type u) [CommRing R] : SpecOf (Linear R) ⟶ SpecOf (Polys R) :=
  Spec.map (CommRingCat.ofHom (cut R))

instance zero_closed (R : Type u) [CommRing R] : IsClosedImmersion (zeroLine R) :=
  IsClosedImmersion.spec_of_surjective _ (onto R)

theorem zero_ideal (R : Type u) [CommRing R] :
    (zeroLine R).ker = sheaf (Ideal.span {X 0}) := by
  rw [zeroLine,Scheme.Hom.ker_Spec_map,CommRingCat.hom_ofHom,kernel]
  rfl

theorem at_radius_zero (w : Fin 2 → R) (i : Fin 2) :
    (cut R).comp (radial w i) = MvPolynomial.C.comp (MvPolynomial.eval w) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,radial_C,cut_C,RingHom.comp_apply,eval_C]
  intro k
  rw [RingHom.comp_apply,radial_X,map_add,map_mul,cut_zero,zero_mul,zero_add,
    cut_C,RingHom.comp_apply,eval_X]

theorem zero_constant (w : Fin 2 → R) (i : Fin 2) :
    zeroLine R ≫ Spec.map (CommRingCat.ofHom (radial w i)) =
      Copies.projection R (Linear R) ≫ atMark w := by
  rw [zeroLine,← Spec.map_comp,← CommRingCat.ofHom_comp,at_radius_zero,
    Copies.projection,atMark,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rfl

theorem mask_one : cut R (filterPoly L i) = 1 := by
  have h := DFunLike.congr_fun (at_radius_zero (W j) i) L.mask
  rw [RingHom.comp_apply,RingHom.comp_apply,L.one,map_one] at h
  exact h

theorem included : Set.range (zeroLine R) ⊆ Set.range (within L i) := by
  rintro _ ⟨x,rfl⟩
  change zeroLine R x ∈ (within L i).opensRange
  rw [within_range]
  change cut R (filterPoly L i) ∉ x.asIdeal
  rw [mask_one]
  exact fun h => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)

end
end EPI.Incidence.Coble.ExceptionalLine
