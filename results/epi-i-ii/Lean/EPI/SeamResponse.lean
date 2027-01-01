import EPI.SeamLinear
import EPI.SeamTotal

/-! A row family whose constant coefficients vanish determines at most one eleven-component response. This definition allows arbitrary binary traces, not just plane traces. -/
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

structure Reading (x : Point K) (f : R K) (w r : Levels → R K) : Prop where
  homogeneous : ∀ i, (r i).IsHomogeneous 22
  simple : ∀ i, w i ∈ markedIdeal (0,0) ^ 1
  agrees : ∀ i, Along (1+2*i.val) (profile x f r i - atNode x (w i))

def Response (x : Point K) (f : R K) (w : Levels → R K) (z : Fin 11 → K) : Prop :=
  ∃ (r : Levels → R K) (h : Reading x f w r), differences x ⟨r 0,h.homogeneous 0⟩ = z

theorem Reading.add (l : Reading x f w r) (t : Reading x f w' r') :
    Reading x f (w+w') (r+r') := by
  refine ⟨fun i => (l.homogeneous i).add (t.homogeneous i),
    fun i => Ideal.add_mem _ (l.simple i) (t.simple i),fun i => ?_⟩
  rw [profile_add,Pi.add_apply,Pi.add_apply,map_add,add_sub_add_comm]
  exact (l.agrees i).add (t.agrees i)

theorem Reading.smul (l : Reading x f w r) (a : K) : Reading x f (a • w) (a • r) := by
  refine ⟨fun i => (Image.forms K 2 22).smul_mem a (l.homogeneous i),fun i => ?_,fun i => ?_⟩
  · rw [Pi.smul_apply,smul_eq_C_mul];exact Ideal.mul_mem_left _ _ (l.simple i)
  rw [profile_smul,Pi.smul_apply,smul_eq_C_mul,map_mul,atNode_C,← mul_sub]
  exact (Along.regular (C a)).scale (l.agrees i)

theorem Response.add (l : Response x f w z) (t : Response x f w' z') :
    Response x f (w+w') (z+z') := by
  obtain ⟨r,h,rfl⟩ := l
  obtain ⟨s,y,rfl⟩ := t
  refine ⟨_,h.add y,?_⟩
  rw [← map_add]
  apply congrArg (differences x)
  exact Subtype.ext rfl

theorem Response.smul (l : Response x f w z) (a : K) : Response x f (a • w) (a • z) := by
  obtain ⟨r,h,rfl⟩ := l
  refine ⟨_,h.smul a,?_⟩
  rw [← map_smul]
  apply congrArg (differences x)
  exact Subtype.ext rfl

theorem Response.sub (l : Response x f w z) (t : Response x f w' z') :
    Response x f (w-w') (z-z') := by
  simpa only [neg_one_smul,sub_eq_add_neg] using l.add (t.smul (-1))

end
end EPI.Incidence.Coble.Seam
