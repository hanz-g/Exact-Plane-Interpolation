import EPI.SeamLocalDiskCertificate

/-! On the last nonzero coordinate chart Euler's identity recovers the omitted partial. Away from the ten marks every finite root stays simple. -/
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

theorem last_middle (F : H 3 K) :
    pderiv 1 (lastPlane K F) = lastPlane K (pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [last_C,pderiv_C,pderiv_C,map_zero]
  | add f g h j => rw [map_add,map_add,h,j,map_add,map_add]
  | mul_X f j h =>
    rw [map_mul,pderiv_mul,h,pderiv_mul,map_add,map_mul,map_mul,last_X]
    fin_cases j <;> simp

theorem last_lift (b : F.IsHomogeneous d) (a : Singular z (lastPlane K F)) :
    Singular (present z) F := by
  obtain ⟨k,c⟩ := a
  have u := c 0
  have v := c 1
  rw [last_partial,last_eval] at u
  rw [last_middle,last_eval] at v
  rw [last_eval] at k
  have w := Image.diff_euler b (present z)
  refine ⟨k,fun i => ?_⟩
  fin_cases i
  · exact u
  · exact v
  simpa [Image.diff,present,Fin.sum_univ_three,k,u,v] using w

theorem plane_trans [CharZero K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (p : eval z (lastPlane K F) = 0) (k : eval z (X 1) = 0) :
    ¬ Tangent z (lastPlane K F) (X 1) := by
  rw [eval_X] at k
  have w : z = ![z 0,0] := by funext i;fin_cases i <;> simp [k]
  obtain ⟨i,t⟩ := (line_test e l (z 0)).mp (by rw [← w];exact p)
  have d := (line_contact e l z).mpr ⟨i,w.trans (by rw [t];rfl)⟩
  exact independent_iff.mp d.trans

end
end EPI.Incidence.Coble.LocalDisk
