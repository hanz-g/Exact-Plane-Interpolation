import EPI.SeamFlatPatch

/-! Both ambient charts are domains by the primitive linear equation criterion. -/
namespace EPI.Incidence.Coble.SeamFlat
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

variable {d₀ : Bin K} {i : Face}

def stepOnPlane (K : Type*) [Field K] : Plane K := MvPolynomial.C PowerSeries.X

theorem step_on_plane_ne (K : Type*) [Field K] : stepOnPlane K ≠ 0 :=
  MvPolynomial.C_ne_zero.mpr PowerSeries.X_ne_zero

theorem plane_rel (l : residualBase S ≠ 0) : IsRelPrime S.base (stepOnPlane K) := by
  intro d a b
  obtain ⟨v,u⟩ := b
  have n : MvPolynomial.map PowerSeries.constantCoeff d ≠ 0 := by
    intro z
    exact l ((parameter_iff _).mp ((parameter_iff d).mpr z |>.trans a))
  have k : MvPolynomial.map PowerSeries.constantCoeff (stepOnPlane K) = 0 :=
    (parameter_iff _).mp dvd_rfl
  rw [u,map_mul] at k
  obtain ⟨t,w⟩ := (parameter_iff v).mpr ((mul_eq_zero.mp k).resolve_left n)
  refine isUnit_iff_exists_inv.mpr ⟨t,mul_left_cancel₀ (step_on_plane_ne K) ?_⟩
  rw [mul_one,mul_left_comm,← show v = stepOnPlane K * t from w,← u]

theorem base_ne (l : residualBase S ≠ 0) : S.base ≠ 0 := by
  intro b
  apply l
  rw [residualBase,b,map_zero]

theorem space_prime (l : residualBase S ≠ 0) (i : Face) : Prime (space i S) := by
  have k := plane_rel l
  cases i
  · have e := (irreducible_C_mul_X_add_C (base_ne l) k.neg_right).prime
    rw [map_neg,← sub_eq_add_neg] at e
    exact e
  have e := (irreducible_C_mul_X_add_C (step_on_plane_ne K) k.symm.neg_right).prime
  rw [map_neg,← sub_eq_add_neg] at e
  exact e
end
end EPI.Incidence.Coble.SeamFlat
