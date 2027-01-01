import EPI.BridgeOld

/-! One contact and its exceptional partner force the moving line. This isolates the one-dimensional image to be divided out of the eleven differences. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}
variable {x : Point K} {e : FieldOfDefinition →+* K} {a b : K}

variable {l : EPI.Incidence.value Marked.system x = 0} {o : Marked.Open x}

open Module

variable {i : Label}

theorem line_values (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0)
    (i : Fin 4) : atPair (contact x (i.castAdd 18)) 1 (U x) = 0 ∧
    atPair (contact x (i.castAdd 18)) 1 (Image.W x) ≠ 0 := by
  let p := contact x (i.castAdd 18)
  have v : (fun j => atPair p 1 (V x j)) = onLine x (Term.atPoint x (anchor i)) :=
    V_eval x p 1
  rw [evaluate] at v
  have y : atPair p 1 (V x 1) = Term.atPoint x (Y (anchor i)) := congrFun v 1
  have z : atPair p 1 (V x 2) = Term.atPoint x (Z (anchor i)) := congrFun v 2
  rw [factor_y,map_mul,map_mul,pair_left,pair_right,mul_one,anchor,line_eq l i] at y
  rw [factor_z,map_mul,map_mul,pair_left,pair_right,mul_one] at z
  exact ⟨(mul_eq_zero.mp y).resolve_left (o.nonzero _),fun d => o.line i
    (z.symm.trans (by rw [d,mul_zero]))⟩

theorem old_vanish (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0)
    (a : K) (i : Label) : atPair (contact x i) 1 (old x a 0) = 0 := by
  rcases all_labels i with ⟨j,rfl⟩|⟨j,rfl⟩
  · simp [old,(line_values o l j).1]
  rw [old,map_mul,finite_vanish,mul_zero]

theorem old_paired (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0)
    (a b : K) : paired x (old x a b) ↔ b = 0 := by
  constructor
  · intro v
    have k : atPair (contact x 11) 1 (Cusp.finite x) = 0 :=
      finite_vanish x (7,true)
    have z : normalized x (old x a b) 0 = normalized x (old x a b) 11 := v 0
    have d := line_values o l 0
    change atPair (contact x 0) 1 _ = 0 ∧ atPair (contact x 0) 1 _ ≠ 0 at d
    have e : atPair (contact x 0) 1 (Cusp.finite x) ≠ 0 := finite_avoid o 0
    simpa [normalized,old,k,d.1,d.2,e,o.nonzero,div_eq_zero_iff] using z
  rintro rfl i
  simp [normalized,old_vanish o l]

theorem old_ne (o : Marked.Open x) : old x 1 0 ≠ 0 := by
  intro t
  have h := congrArg (atPair 1 0) t
  have b : atPair 1 0 (Cusp.finite x) = 1 := (endpoints_finite x).2
  have d : x 4 ≠ 0 := o.top
  simp [old,b,U,d] at h

end
end EPI.Incidence.Coble.Bridge
