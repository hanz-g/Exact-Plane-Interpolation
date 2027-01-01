import EPI.SeamLocalDiskFast

/-! The same smoothness test for the slow equation in the identical charts. -/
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

theorem slow_constant (d : SlowContacts.Matches S 1 q₁ L₀) (h : regular S z) : regular L₀ z := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [residualRows,Function.comp_apply,d.leading]
    intro u
    have v := u.1
    rw [map_one] at v
    exact one_ne_zero v
  · rw [residualBase,d.base]
    exact h.base
  · intro _ p
    rw [residualRows,Function.comp_apply,d.leading,map_one] at p
    exact (one_ne_zero p).elim
  intro _
  exact (d.regular z).1.2.2.1

theorem slow_first [CharZero K] [IsAlgClosed K] (N : SlowContacts.Atlas T s)
    (h : regular (T.first i) z) : regular (N.first i) z := by
  have d := N.first_eq i
  refine ⟨?_,?_,?_,?_⟩
  · rw [residualRows,Function.comp_apply,d.leading]
    intro a
    have k := a.2 0
    simp at k
  · rw [residualBase,d.base]
    exact h.base
  · intro p u
    exact independent_iff.mp (N.transverse (i:=i) (z:=z) ⟨p,u⟩).trans
  intro p
  exact (N.section i z p).1.2.2.1

structure SlowRegular (N : SlowContacts.Atlas T s) : Prop where
  plane : ∀ z, ¬ OnMark (point e) (present z) → regular N.line z
  old : ∀ r i z, z 0 = 0 → regular (N.old r i) z
  first : ∀ i z, z 0 = 0 → regular (N.first i) z

theorem slow_regular [CharZero K] [IsAlgClosed K] (b : FastRegular T)
    (N : SlowContacts.Atlas T s) : SlowRegular N :=
  ⟨fun _ h => slow_constant N.line_eq (b.plane _ h),
    fun r i _ h => slow_constant (N.old_eq r i) (b.old r i _ h),
    fun i _ h => slow_first N (b.first i _ h)⟩

end
end EPI.Incidence.Coble.LocalDisk
