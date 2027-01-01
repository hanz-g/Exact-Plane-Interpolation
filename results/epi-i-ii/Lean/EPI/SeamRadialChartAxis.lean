import EPI.SeamRadialChartOrder

/-! Under the polynomial equivalence the native map is precisely the polar substitution. The two charts exhaust the Proj. -/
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
theorem polynomial_coeff (R : Type u) [CommRing R] (i : Fin 2) :
    (polynomial R i).toRingEquiv.toRingHom.comp (algebraMap (Polys R) (AxisRing R i)) =
      polarMap i := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,polarMap_C]
    exact (polynomial_apply (C a) i).trans
      (by
        change order R i (TauCeti.coordinateBlowupSubst Set.univ i
          (algebraMap R (Polys R) a)) = algebraMap R (Polys R) a
        rw [AlgHom.commutes,AlgEquiv.commutes])
  intro k
  rw [RingHom.comp_apply,polarMap_X]
  change polynomial R i (algebraMap (Polys R) (AxisRing R i) (X k)) = _
  have p : k = i ∨ k = i.rev := by fin_cases i <;> fin_cases k <;> decide
  rcases p with rfl|rfl
  · rw [on_pivot,PlaneBlowup.ray_eq,mul_one]
  rw [on_other,PlaneBlowup.ray_rev]

theorem axis_mem (R : Type u) [CommRing R] (i : Fin 2) :
    X i ∈ origin R := Ideal.subset_span ⟨i,Set.mem_univ _,rfl⟩

def axis (R : Type u) [CommRing R] (i : Fin 2) : SpecOf (AxisRing R i) ⟶ Rees (origin R) :=
  affineBlowupι (Localization.Away (X i : Polys R)) (axis_mem R i)

instance axis_open (R : Type u) [CommRing R] (i : Fin 2) :
    IsOpenImmersion (axis R i) := by unfold axis;infer_instance

theorem axis_cover (R : Type u) [CommRing R] :
    ⨆ i, (axis R i).opensRange = ⊤ := by
  have e : Ideal.span (Set.range (MvPolynomial.X : Fin 2 → Polys R)) = origin R :=
    by rw [origin,Set.image_univ]
  exact iSup_opensRange_affineBlowupι e

end
end EPI.Incidence.Coble.RadialChart
