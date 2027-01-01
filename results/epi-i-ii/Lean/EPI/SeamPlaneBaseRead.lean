import EPI.SeamPlaneBaseMorphism

/-! Polynomial dehomogenization commutes with coefficient change on the actual homogeneous localizations. -/
namespace EPI.Incidence.Coble.PlaneBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.Copies (SpecOf)
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable (σ : R →+* S)
theorem coordinate (i k : Fin (n+1)) :
    MvPolynomial.map σ (ProjCoordinates.coords R i k) = ProjCoordinates.coords S i k := by
  by_cases e : k = i
  · rw [e,pivot,pivot,map_one]
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq e
  rw [free,free,map_X]

def readAfter (i : Fin (n+1)) : MvPolynomial (Fin (n+1)) R →+* MvPolynomial (Fin n) S :=
  (ProjCoordinates.dehom S i).toRingHom.comp (PlaneBase.coeff σ n).toRingHom

theorem commute (i : Fin (n+1)) :
    (MvPolynomial.map σ).comp (ProjCoordinates.dehom R i).toRingHom = readAfter σ i := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.map σ (ProjCoordinates.dehom R i (C a)) = ProjCoordinates.dehom S i (MvPolynomial.map σ (C a))
    simp [ProjCoordinates.dehom]
  intro k
  change MvPolynomial.map σ (ProjCoordinates.dehom R i (X k)) = ProjCoordinates.dehom S i (MvPolynomial.map σ (X k))
  rw [ProjCoordinates.dehom_X,map_X,ProjCoordinates.dehom_X,coordinate]

theorem pivot_after (i : Fin (n+1)) : readAfter σ i (X i) = 1 := by
  rw [← commute,RingHom.comp_apply]
  change MvPolynomial.map σ (ProjCoordinates.dehom R i (X i)) = 1
  rw [ProjCoordinates.dehom_pivot,map_one]

theorem compatibility (i : Fin (n+1)) (h : IsUnit (readAfter σ i (X i))) :
    (MvPolynomial.map σ).comp (affineRead R i) = Away.lift (graded R n) (readAfter σ i) h := by
  have s := adjoin_range_awayXRatio (R:=R) i
  rw [Algebra.adjoin_range_eq_range_aeval,AlgHom.range_eq_top] at s
  apply RingHom.ext
  intro z
  obtain ⟨P,rfl⟩ := s z
  have e := (readAfter σ i).lift_comp_aeval_awayXRatio i (pivot_after σ i)
  have b := congrArg ((MvPolynomial.map σ).comp) (read_comp R i)
  rw [commute] at b
  exact (DFunLike.congr_fun b P).trans (DFunLike.congr_fun e P).symm

end
end EPI.Incidence.Coble.PlaneBase
