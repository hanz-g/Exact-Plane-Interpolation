import EPI.SeamPlaneBaseCentre
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic

/-! Cutting a full polynomial chart by the radius gives the affine line of slopes over the original base ring. -/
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
abbrev Linear (R : Type u) [CommRing R] := MvPolynomial (Fin 1) R

def cut (R : Type u) [CommRing R] : Polys R →+* Linear R :=
  MvPolynomial.eval₂Hom C (fun i => if i = 0 then 0 else X 0)

def back (R : Type u) [CommRing R] : Linear R →+* Polys R :=
  MvPolynomial.eval₂Hom C (fun _ => X 1)

theorem cut_C (a : R) : cut R (C a) = C a := eval₂Hom_C ..

theorem cut_zero (R : Type u) [CommRing R] : cut R (X 0) = 0 := by simp [cut]

theorem cut_one (R : Type u) [CommRing R] : cut R (X 1) = X 0 := by simp [cut]

theorem retraction (R : Type u) [CommRing R] :
    (cut R).comp (back R) = RingHom.id _ := by
  ext x
  · simp [back,cut_C]
  fin_cases x
  simp [back,cut_one]

theorem onto (R : Type u) [CommRing R] : Function.Surjective (cut R) :=
  fun f => ⟨back R f,DFunLike.congr_fun (retraction R) f⟩

theorem kernel (R : Type u) [CommRing R] :
    RingHom.ker (cut R) = Ideal.span {X 0} := by
  have e : (back R).comp (cut R) = (MvPolynomial.aeval (R:=R)
      (fun i : Fin 2 => if i ∈ ({0} : Set (Fin 2))ᶜ then (X i : Polys R) else 0)).toRingHom := by
    ext i
    · simp [cut_C,back]
    fin_cases i <;> simp [cut_zero,cut_one,back]
  have b : Function.Injective (back R) :=
    Function.LeftInverse.injective (g:=cut R) fun x => DFunLike.congr_fun (retraction R) x
  rw [← RingHom.ker_comp_of_injective (cut R) b,e]
  have h := span_X_image_eq_ker_aeval_ite_mem (R:=R) ({0} : Set (Fin 2))
  rw [Set.image_singleton] at h
  exact h.symm

end
end EPI.Incidence.Coble.ExceptionalLine
