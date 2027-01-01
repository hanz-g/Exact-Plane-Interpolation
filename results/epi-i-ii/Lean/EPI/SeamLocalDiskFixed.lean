import EPI.SlowContactsResult

/-! A two-variable slice over an arbitrary coefficient ring. One coordinate is the finite normal ratio, the other is the remaining base coordinate. -/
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
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {m : ℕ} {J : Bin A} {D : Fin (m+1) → Bin A}
variable {h u v : A}

variable {i : Fin 2} {t r : K} {s : A} {E : Fin (m+1) → Bin K}

def graft (i : Fin 2) (a b : A) (k : Fin 2) : A := if k = i then a else b

def freeze (i : Fin 2) (a : A) : Bin A →+* Bin A :=
  eval₂Hom C (graft i (C a) (X 1))

theorem freeze_C (i : Fin 2) (a b : A) : freeze i a (C b) = C b := eval₂Hom_C ..

theorem freeze_X (i k : Fin 2) (a : A) :
    freeze i a (X k) = if k = i then C a else X 1 := eval₂Hom_X' ..

theorem freeze_value (i : Fin 2) (a : A) (x : Fin 2 → A) (F : Bin A) :
    eval x (freeze i a F) = eval (graft i a (x 1)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [freeze_C,eval_C,eval_C]
  | add f g l k => rw [map_add,map_add,l,k,map_add]
  | mul_X f j l =>
    rw [map_mul,map_mul,l,freeze_X,map_mul,eval_X]
    split <;> simp_all [graft]

theorem freeze_map (ρ : A →+* K) (i : Fin 2) (a : A) (F : Bin A) :
    MvPolynomial.map ρ (freeze i a F) =
      PlaneBlowup.restrict i (ρ a) (MvPolynomial.map ρ F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [freeze_C,map_C,restrict_C]
  | add f g l k => rw [map_add,map_add,l,k,map_add,map_add]
  | mul_X f j l =>
    rw [map_mul,map_mul,l,freeze_X,map_mul,map_X,map_mul,restrict_X]
    split <;> simp

omit [CommRing A] in
theorem graft_eta (i : Fin 2) (x : Fin 2 → A) : graft i (x i) (x i.rev) = x := by
  funext k
  fin_cases i <;> fin_cases k <;> simp [graft]

omit [CommRing A] in
theorem graft_left (i : Fin 2) (a b : A) : graft i a b i = a := by simp [graft]

omit [CommRing A] in
theorem graft_right (i : Fin 2) (a b : A) : graft i a b i.rev = b := by
  fin_cases i <;> simp [graft]

theorem graft_map (ρ : A →+* K) (i : Fin 2) (a b : A) :
    ρ ∘ graft i a b = graft i (ρ a) (ρ b) := by
  funext k
  by_cases h : k = i <;> simp [graft,h]

end
end EPI.Incidence.Coble.LocalDisk
