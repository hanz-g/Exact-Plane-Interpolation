import EPI.SeamLocalDiskMain

/-! The middle nonzero coordinate chart, including the point omitted by the other two plane charts. -/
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

def middle (A : Type*) [CommRing A] : MvPolynomial (Fin 3) A →+* Bin A :=
  eval₂Hom C ![X 0,1,X 1]

def represent (z : Fin 2 → K) : Fin 3 → K := ![z 0,1,z 1]

theorem middle_C (a : A) : middle A (C a) = C a := eval₂Hom_C ..

theorem middle_X (k : Fin 3) :
    middle A (X k) = (![X 0,1,X 1] : Fin 3 → Bin A) k := eval₂Hom_X' ..

theorem map_middle (σ : A →+* B) (f : MvPolynomial (Fin 3) A) :
    MvPolynomial.map σ (middle A f) = middle B (MvPolynomial.map σ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [middle_C,map_C,map_C,middle_C]
  | add f g l k => rw [map_add,map_add,l,k,map_add,map_add]
  | mul_X f j h =>
    rw [map_mul,map_mul,h,map_mul,map_X,map_mul,middle_X,middle_X]
    fin_cases j <;> simp

theorem middle_link (l : Linked π F G) : Linked π (middle K F) (middle L G) := by
  obtain ⟨f,rfl,rfl⟩ := l
  exact ⟨middle A f,map_middle _ _,map_middle _ _⟩

theorem middle_eval (F : H 3 K) (z : Fin 2 → K) :
    eval z (middle K F) = eval (represent z) F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [middle_C,eval_C,eval_C]
  | add f g h j => rw [map_add,map_add,h,j,map_add]
  | mul_X f j h =>
    rw [map_mul,map_mul,h,map_mul,eval_X,middle_X]
    fin_cases j <;> simp [represent]

theorem middle_partial (F : H 3 K) (i : Fin 2) :
    pderiv i (middle K F) = middle K (pderiv (![0,2] i) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [middle_C,pderiv_C,pderiv_C,map_zero]
  | add f g h j => rw [map_add,map_add,h,j,map_add,map_add]
  | mul_X f j h =>
    rw [map_mul,pderiv_mul,h,pderiv_mul,map_add,map_mul,map_mul,middle_X]
    fin_cases i <;> fin_cases j <;> simp

theorem middle_lift (b : F.IsHomogeneous d) (a : Singular z (middle K F)) :
    Singular (represent z) F := by
  obtain ⟨k,c⟩ := a
  have u := c 0
  have v := c 1
  rw [middle_partial,middle_eval] at u v
  rw [middle_eval] at k
  have w := Image.diff_euler b (represent z)
  refine ⟨k,fun i => ?_⟩
  fin_cases i
  · exact u
  · simp only [represent,cons_val_zero,cons_val_one] at u v k
    simpa [Image.diff,represent,Fin.sum_univ_three,k,u,v] using w
  exact v

end
end EPI.Incidence.Coble.LocalDisk
