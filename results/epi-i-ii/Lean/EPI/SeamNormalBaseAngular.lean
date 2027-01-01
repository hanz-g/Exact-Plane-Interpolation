import EPI.SeamNormalBasePair

/-! Cancel both branch factors to obtain a pair of genuine quartics for the direction map. -/
namespace EPI.Incidence.Coble.NormalBase
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.PlaneBlowup
variable {K : Type*} [Field K] {e : FieldOfDefinition →+* K} {x : Point K}
variable {i k l : Fin 2} {u v z w : Fin 2 → K} {P B : Fin 3 → K}
variable {j : Ten} {n : Node} {b : Bool} {F : H 3 K} {p : K × K}
variable {f : H 2 K} {q : Fin 2 → H 3 K} {a c : K}

theorem quotient_exists (e : FieldOfDefinition →+* K) (j : Ten) (k : Fin 2) :
    pair (point e) j ∣ pull (point e) (originAt (site (point e) j) k) := by
  have a := origin_divides e j false k
  have b := origin_divides e j true k
  obtain ⟨r,h⟩ := a
  rw [h] at b
  have t : ¬ line (point e) j true ∣ line (point e) j false := by
    rintro ⟨u,l⟩
    have g := other_line e j true
    change eval _ (line (point e) j false) ≠ 0 at g
    rw [l,map_mul,line,vanish_self,zero_mul] at g
    exact g rfl
  obtain ⟨q,g⟩ := ((line_prime (point e) j true).dvd_or_dvd b).resolve_left t
  exact ⟨q,h.trans (by rw [g]; exact (mul_assoc _ _ _).symm)⟩

def numerator (e : FieldOfDefinition →+* K) (j : Ten) (k : Fin 2) :=
  (quotient_exists e j k).choose

theorem divides (e : FieldOfDefinition →+* K) (j : Ten) :
    Factors (point e) (site (point e) j) (pair (point e) j) (numerator e j) :=
  fun k => (quotient_exists e j k).choose_spec

theorem numerator_hom (e : FieldOfDefinition →+* K) (j : Ten) (k : Fin 2) :
    (numerator e j k).IsHomogeneous 4 := by
  apply homogeneous_quotient (pair_deg (point e) j) (pair_ne (point e) j)
  rw [← divides e j k]
  exact pull_hom _ (origin_hom ..)

def angular (e : FieldOfDefinition →+* K) (j : Ten) (u : Fin 2 → K) :=
  branchRay (numerator e j) u

theorem displacement (e : FieldOfDefinition →+* K) (j : Ten) (u : Fin 2 → K) (k : Fin 2) :
    projected (site (point e) j) (Image.atPair (point e) u) k =
      eval u (pair (point e) j) * angular e j u k := by
  have h := congrArg (eval u) (divides e j k)
  rw [pull_at,originAt,map_sub,map_mul,eval_C,eval_X,eval_X,map_mul] at h
  exact h
end
end EPI.Incidence.Coble.NormalBase
