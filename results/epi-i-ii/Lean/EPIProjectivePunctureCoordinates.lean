import EPIPunctureExtension
import EPIGridRegularSequence
import EPIPaperICriticalProperRelativeProjectiveX0Affine
import EPIPaperICriticalProperRelativeTwistFrameModule
import TauCeti.Topology.Sheaves.Presheaf

/-! Extension of sections of the actual projective twist from the
complement of finitely many marked points, over an arbitrary ring. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open scoped AlgebraicGeometry
open Bridge
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R]

theorem equiv_regular {S : Type*} [CommRing S] (e : R ≃+* S)
    {r : R} (h : IsLeftRegular r) : IsLeftRegular (e r) := by
  intro a b
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  intro t
  dsimp only at t
  rw [← map_mul, ← map_mul] at t
  exact congrArg e (h (e.injective t))

theorem Saturated.map {S : Type*} [CommRing S] (e : R ≃+* S)
    {r t : R} (h : Saturated r t) : Saturated (e r) (e t) := by
  intro a
  obtain ⟨b,rfl⟩ := e.surjective a
  intro k
  apply map_dvd e
  apply h
  simpa only [map_mul,e.symm_apply_apply] using map_dvd e.symm k

def planeRing (R : Type u) [CommRing R] :
    Bin R ≃+* Γ(PlaneProj R,XZeroOpen R) :=
  (RingEquiv.ofBijective (xZeroDehom R) (xZeroDehom_bijective R)).symm.trans
    (Proj.basicOpenIsoAway (planeGrading R) (xZero R) (xZero_degree R)
      Nat.zero_lt_one).commRingCatIsoToRingEquiv

theorem plane_affine (R : Type u) [CommRing R] : IsAffineOpen (XZeroOpen R) :=
  Proj.isAffineOpen_basicOpen (planeGrading R) (xZero R) (xZero_degree R) Nat.zero_lt_one

theorem plane_scalar {d : ℕ} (F : planeGrading R d) :
    planeRing R (TauCeti.dehomogenize (R := R) (0 : Fin 3) F.val) = xZeroScalar R F := by
  rw [← xZeroDehom_normalizedHomogeneous]
  let e := RingEquiv.ofBijective (xZeroDehom R) (xZeroDehom_bijective R)
  change Proj.awayToSection (planeGrading R) (xZero R)
    (e.symm (e (normalizedHomogeneous R F))) = _
  rw [e.symm_apply_apply]
  rfl

end
end EPI.Incidence.Coble.Hartogs
