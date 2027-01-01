import EPI.SeamFlatFactor

/-! The original plane ring embeds in each ambient face. The coefficient of the ratio is its exceptional factor. -/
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

abbrev Surface (i : Face) (S : Expansion K m) := Ambient K ⧸ Ideal.span {space i S}

abbrev onFace (i : Face) (S : Expansion K m) : Ambient K →+* Surface i S :=
  Ideal.Quotient.mk _

theorem surface_domain (l : residualBase S ≠ 0) (i : Face) : IsDomain (Surface i S) := by
  have p := space_prime l i
  have : (Ideal.span {space i S}).IsPrime := (Ideal.span_singleton_prime p.ne_zero).mpr p
  exact Ideal.Quotient.isDomain _

theorem onFace_zero (i : Face) (S : Expansion K m) : onFace i S (space i S) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem space_coeff (i : Face) (S : Expansion K m) :
    (space i S).coeff 1 = scale i S := by
  have y : vertical K = C (stepOnPlane K) := rfl
  cases i <;> simp [space,scale,y,coeff_mul_X]

theorem scale_ne (l : residualBase S ≠ 0) (i : Face) : scale i S ≠ 0 := by
  cases i
  · exact base_ne l
  exact step_on_plane_ne _

theorem plane_injective (l : residualBase S ≠ 0) (i : Face) :
    Function.Injective (baseMap (A:=Surface i S) (K:=K) (onFace i S)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f k
  by_contra b
  have y : space i S ∣ C f := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp k)
  have u := eq_C_of_natDegree_le_zero
    ((natDegree_le_of_dvd y (C_ne_zero.mpr b)).trans (le_of_eq (natDegree_C f)))
  have e := congrArg (fun P : Ambient K => P.coeff 1) u
  simp only [space_coeff,coeff_C,ite_false,one_ne_zero] at e
  exact scale_ne l i e
end
end EPI.Incidence.Coble.SeamFlat
