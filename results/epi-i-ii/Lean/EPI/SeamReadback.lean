import EPI.SeamResponse

/-! Uniqueness of the obstruction vector on the quotient of the twelve row spaces by the prescribed powers of the maximal ideal. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

variable {w' r' : Levels → R K} {z z' : Fin 11 → K}

def Small (w : Levels → R K) : Prop :=
  ∀ i, w i ∈ markedIdeal (0,0) ^ (1+2*i.val)

theorem Reading.representative (o : Marked.Open x) (l : Reading x f w r) (t : Small (w-w')) :
    Reading x f w' r := by
  refine ⟨l.homogeneous,fun i => ?_,fun i => ?_⟩
  · have b : w i - w' i ∈ markedIdeal (0,0) ^ 1 :=
      Ideal.pow_le_pow_right (by omega) (t i)
    simpa only [sub_sub_cancel] using Ideal.sub_mem _ (l.simple i) b
  have a := (l.agrees i).add (along_of_mem o (t i))
  rwa [Pi.sub_apply,map_sub,sub_add_sub_cancel] at a

theorem Response.replace (o : Marked.Open x) (l : Response x f w z) (t : Small (w-w')) :
    Response x f w' z := by
  obtain ⟨r,h,v⟩ := l
  exact ⟨r,h.representative o t,v⟩

theorem Response.constant (l : Response x f w z) (i) : w i ∈ markedIdeal (0,0) ^ 1 := by
  obtain ⟨_,h,_⟩ := l
  exact h.simple i

theorem response_zero (x : Point K) (f : R K) : Response x f 0 0 := by
  have b : profile x f (0 : Levels → R K) = 0 := by
    simpa only [sub_self] using profile_sub x f (0 : Levels → R K) 0
  have t : Reading x f 0 0 := by
    refine ⟨fun _ => isHomogeneous_zero ..,fun _ => Ideal.zero_mem _,fun i => ?_⟩
    simp only [b,Pi.zero_apply,map_zero,sub_self];exact Along.zero _
  refine ⟨0,t,?_⟩
  rw [Bridge.difference_zero]
  simp [Bridge.paired,Bridge.normalized]

theorem Response.detect [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Aligned (point e) f) (l : Response (point e) f w z) (h : Small w) : z = 0 := by
  obtain ⟨r,p,rfl⟩ := l
  have a : Contact (profile (point e) f r) := by
    intro i
    have t := (p.agrees i).add (along_of_mem (opens e) (h i))
    rwa [sub_add_cancel] at t
  have m : Bridge.matched (r 0) 11 (polynomial r) :=
    ⟨polynomial_bidegree p.homogeneous,a.recover e u,leading r⟩
  rw [Bridge.difference_zero]
  exact (matching (opens e) (point_solves e) (p.homogeneous 0)).mp
    ⟨_,m,fun _ t => t.single m⟩

theorem Response.unique [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Aligned (point e) f) (l : Response (point e) f w z) (t : Response (point e) f w' z')
    (h : Small (w-w')) : z = z' :=
  sub_eq_zero.mp ((l.sub t).detect e u h)

end
end EPI.Incidence.Coble.Seam
