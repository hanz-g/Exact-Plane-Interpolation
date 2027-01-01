import EPI.SeamMomentsClear

/-! Rigidity over arbitrary commutative algebras. Preservation is expressed only by vanishing products, with neither a chosen permutation nor any reducedness hypothesis. -/
namespace EPI.Incidence.Coble.Moments
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.FastContacts
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} [Fintype ι] {f g : ι → A} {a b : A} {x : Point K}
variable {e : FieldOfDefinition →+* K} {n : ℕ}

variable {I : Ideal A} {d x₀ : A}

theorem affine_rigidity (l : Distinct f) (c : IsUnit (Fintype.card ι : A))
    (u : IsUnit (moment f 2)) (v : IsUnit (moment f 3)) (p : IsUnit a)
    (r : Carries f (fun i => a*f i+b)) : a = 1 ∧ b = 0 := by
  have z (I : Ideal A) (k : I.IsPrime) : ∃ d, d ∉ I ∧ d*(a-1) = 0 ∧ d*b = 0 := by
    obtain ⟨w,d,m,n⟩ := clear_permutation k l (l.affine p b) r
    exact ⟨d,m,rigid_cleared c u v w n⟩
  constructor
  · apply sub_eq_zero.mp
    apply detect
    intro I k
    obtain ⟨d,m,n,_⟩ := z I k
    exact ⟨d,m,n⟩
  apply detect
  intro I k
  obtain ⟨d,m,_,n⟩ := z I k
  exact ⟨d,m,n⟩

theorem marked_ring [CharZero K] (e : FieldOfDefinition →+* K) (σ : K →+* A)
    (p : IsUnit a) (r : Carries (σ ∘ parameters (point e))
      (fun i => a*σ (parameters (point e) i)+b)) : a = 1 ∧ b = 0 := by
  have k : IsUnit (Fintype.card (Fin 11) : K) := by
    rw [Fintype.card_fin,isUnit_iff_ne_zero]
    norm_num
  have y := k.map σ
  rw [map_natCast] at y
  have u := (isUnit_iff_ne_zero.mpr (marked_two e)).map σ
  have v := (isUnit_iff_ne_zero.mpr (marked_three e)).map σ
  rw [moment_map] at u v
  apply affine_rigidity _ y u v p r
  intro i j n
  have d := (parameter_inj (point_solves e) (opens e)).ne n
  have t := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr d)).map σ
  rw [map_sub] at t
  exact t
end
end EPI.Incidence.Coble.Moments
