import EPI.SeamVelocity

/-! The tests on the total arc only require the added displacement at the first node. The old velocity is recovered from the marked coefficients themselves. -/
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

variable {G : Fin (m+1) → R K} {g' : Fin (m+1) → A}

variable {P₀ : K × K} {h : K}

open EPI.Incidence.Coble.Torsion
variable {L S : Type*} [Field L] [CommRing S] {π : Place S K L}
    {v' : Ten → L × L} {j' f' : R L} {P' : L × L} {h' : L}
    {W' G' : Fin (m+1) → R L}

open EPI.Incidence.Coble.Normal
variable {w' g'' : Levels → R L} {u₀ u₁ : Motion K} {U : Fin 2 → K} {arc : Arc π}

theorem read_value (arc : Arc π) {c : K} {d : L} (l : Related π c d) :
    ∃ t, Lead arc c t d := by
  obtain ⟨y,rfl,rfl⟩ := l
  exact ⟨(arc.first y).snd,y,by rw [← arc.value];rfl,rfl⟩

theorem read_marks (arc : Arc π) (l : MarkedPair π v v') : ∃ u, ArcMotion arc v v' u := by
  have h (i j) : Related π (markCoordinate (v i) j) (markCoordinate (v' i) j) := by
    fin_cases j
    · exact (l i).1
    exact (l i).2
  choose u t using fun i j => read_value arc (h i j)
  exact ⟨u,t⟩

theorem update_motion (l : ArcMotion arc v v' u₀) (q : v' 0 = (0,0))
    (y : ∀ i, Lead arc 0 (U i) (markCoordinate P' i)) :
    ArcMotion arc v (Function.update v' 0 P') (u₀ + Pi.single 0 U) := by
  intro i k
  rw [Pi.add_apply,Pi.add_apply]
  by_cases t : i = 0
  · subst i
    rw [Pi.single_eq_same,Function.update_self]
    have r := (l 0 k).add (y k)
    have z : markCoordinate (v' 0) k = 0 := by rw [q];fin_cases k <;> rfl
    rwa [z,zero_add,add_zero] at r
  rw [Pi.single_eq_of_ne t,Function.update_of_ne t]
  simpa using l i k

theorem Lifted.fiber [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (t : Lifted π (point e) j w v' P' h' j' f' w' g'') (z : Actual (site (point e)) J j)
    (d : ∀ i, Lead arc 0 (U i) (markCoordinate P' i))
    (b : Aligned (point e) (direction U j)) :
    Effective (Function.update v' 0 P') fast ∧
      CuspFiber π (point e) (Function.update v' 0 P') := by
  obtain ⟨u,l⟩ := read_marks arc t.marked
  have a := test_old z l t.special t.sextic b
  have y := t.both z.nz
  exact ⟨y.1,a.fiber (update_motion l t.first d) z y.2⟩

end
end EPI.Incidence.Coble.Seam
