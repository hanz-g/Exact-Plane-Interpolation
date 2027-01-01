import EPI.SeamLocalDiskMiddle

/-! The middle chart is disjoint from the residual line, and the normal equation has only simple finite roots there. -/
namespace EPI.Incidence.Coble.LocalDisk
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

variable {S : Expansion K 11} {L₀ : Expansion K 1}
variable {g₁ f₁ : Bin (PowerSeries K)} {q₁ : Bin (Geometric K)}
variable {T : FastContacts.Family e v q}

variable {P : Fin 2 → Geometric K} {s : Bin (Geometric K)}
variable {N : SlowContacts.Atlas T s}

def middleLayers (W : Levels → Bin K) := middle K ∘ sheets W
def middleCurve (d : ℕ) (q : Bin (Geometric K)) :=
  middle (Geometric K) (ValuedArc.form d q)

theorem middle_regular [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) W R₀) (l : Equation (point e) F)
    (h : ¬ OnMark (point e) (represent z)) :
    RegularAt z (middle K F) (middleLayers W) := by
  have n : represent z ≠ 0 := fun t => one_ne_zero (congrFun t 1 : (1:K) = 0)
  have r := ordinary_regular e s l h n
  have p : middleLayers W 0 = 1 := by
    rw [middleLayers,Function.comp_apply,sheet_zero s.base,middle_X]
    rfl
  refine ⟨?_,fun b => r.base (middle_lift l.degree b),?_,?_⟩
  · rw [p]
    intro q
    have a := q.1
    rw [map_one] at a
    exact one_ne_zero a
  · intro _ b
    rw [p,map_one] at b
    exact (one_ne_zero b).elim
  intro a
  rw [middle_eval] at a
  have d : fiberAt z (middleLayers W) = fiberAt (represent z) (sheets W) := by
    simp only [fiberAt,middleLayers,Function.comp_apply,middle_eval]
  rw [d]
  exact r.finite a

theorem middle_stack (F : H 3 K) (U : Levels → H 3 K) (a : K) :
    middle K (stack F a U) = stack (middle K F) a (middle K ∘ U) := by
  simp only [stack,eval_poly,map_sum,map_mul,map_pow,middle_C,Function.comp_apply]

theorem middle_expansion (l : Equation (point e) F)
    (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y) :
    ∃ t, Realizes t (middle K F) (middleLayers W) (middleCurve 67 (fastForm (genericMap K) y)) := by
  have r := p.lifted k (generic_inj K)
  have h := (of_coeff r.special).forms 6
  rw [recover_form l.degree] at h
  refine realize_stack (middle_link h) (fun j => middle_link (sheet_link r.plane j)) ?_
  have d : Smoothing.Bounded (generic (genericMap K) y) := decode_bound (genericMap K ∘ y)
  rw [middleCurve,fastForm,form_stack d.degree _ d.layers,middle_stack]
  rfl

end
end EPI.Incidence.Coble.LocalDisk
