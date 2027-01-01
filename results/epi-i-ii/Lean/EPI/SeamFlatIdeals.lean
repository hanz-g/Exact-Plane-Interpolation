import EPI.SeamFlatCartier

/-! Ideals in the original polynomial ring are compared on the actual Rees surface. -/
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

def totalIdeal (S : Expansion K m) (i : Face) :=
  pairIdeal (space i S) (C (whole S))

def strictIdeal (S : Expansion K m) (i : Face) :=
  pairIdeal (space i S) (divisor i S)

theorem pair_modulo (l : Specialization σ f) (g x : A) :
    x ∈ pairIdeal f g ↔ σ g ∣ σ x := by
  rw [pairIdeal,Ideal.mem_span_pair]
  constructor
  · rintro ⟨a,b,rfl⟩
    rw [map_add,map_mul,map_mul,l.parameter,mul_zero,zero_add]
    exact dvd_mul_left _ _
  rintro ⟨t,w⟩
  obtain ⟨b,rfl⟩ := l.onto t
  have v : f ∣ x-b*g := (l.exact _).mp (by rw [map_sub,map_mul,w,mul_comm,sub_self])
  obtain ⟨a,k⟩ := v
  exact ⟨a,b,by rw [mul_comm a,← k,sub_add_cancel]⟩

theorem compare_ideals (l : Specialization σ f) (e : σ u = σ a ^ m * σ g)
    (b : σ a ∣ σ h) :
    pairIdeal f u ≤ pairIdeal f g ∧ ∀ x ∈ pairIdeal f g, h^m*x ∈ pairIdeal f u := by
  constructor
  · intro y k
    rw [pair_modulo l,e] at k
    exact (pair_modulo l _ _).mpr ((dvd_mul_left _ _).trans k)
  intro y k
  rw [pair_modulo l,e,map_mul,map_pow]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd b m) ((pair_modulo l _ _).mp k)

theorem mod_space (l : residualBase S ≠ 0) (i : Face) :
    Specialization (B:=Surface i S) (A:=Ambient K) (onFace i S) (space i S) where
  onto := Ideal.Quotient.mk_surjective
  exact x := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  param x k := (mul_eq_zero.mp k).resolve_left (by
    intro b
    have u := space_coeff i S
    rw [b,coeff_zero] at u
    exact scale_ne l i u.symm)
theorem scale_divides (S : Expansion K m) (i : Face) :
    onFace i S (C (scale i S)) ∣ onFace i S (vertical K) := by
  have s := (scaled (A:=Surface i S) (K:=K) (i:=i) (S:=S) (ρ:=onFace i S)
    (onFace_zero i S)).2
  exact ⟨_,s.symm⟩

theorem strict_bounds (l : residualBase S ≠ 0) (i : Face) :
    totalIdeal S i ≤ strictIdeal S i ∧
      ∀ x ∈ strictIdeal S i, vertical K ^ m * x ∈ totalIdeal S i := by
  have t := compare_ideals (mod_space l i)
    (u:=C (whole S)) (a:=C (scale i S)) (g:=divisor i S) (m:=m) (h:=vertical K)
    (surface_factor S i) (scale_divides S i)
  exact t
end
end EPI.Incidence.Coble.SeamFlat
