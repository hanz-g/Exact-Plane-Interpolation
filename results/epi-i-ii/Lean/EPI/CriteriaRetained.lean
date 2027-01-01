import EPI.CriteriaDirect

/-! Specify the marked blow-up for the clipped tests. An even center may lose
its three zero orders. Every other direction is retained in both tests. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

open EPI.Collision
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  (n : J → ℕ) (q : I → Cluster K) (w : I → Orders) (keep : I → Bool)

def Policy : Prop := ∀ i, keep i = false →
  (q i).v.core.even = true ∧ near (q i).orders = 0

def Supported : Prop := ∀ i, keep i = false → near (w i) = 0

def count (J : Type*) [Fintype J] (keep : I → Bool) :=
  Fintype.card J + Fintype.card I + 3 * (Finset.univ.filter (fun i => keep i = true)).card

def above (n : J → ℕ) (j : J) := n j + 1

def shiftMarks (w : I → Orders) (keep : I → Bool) (i : I) : Orders :=
  combine (w i) ⟨1,(keep i).toNat,(keep i).toNat,(keep i).toNat⟩

omit [Fintype I] in
theorem support_lists [DecidableEq I] (a : Policy q keep) : Lists q (fun v => Supported v keep) := by
  have e (X Y : Finset (Odd q)) (S : Finset (Even q)) :
      Supported (orderAt q X Y S) keep := by
    intro i t
    obtain ⟨b,c⟩ := a i t
    rw [even_at q X Y S ⟨i,b⟩]
    split
    · simp only [near,Orders.up] at c ⊢
      omega
    · exact c
  exact ⟨fun X S => e X ∅ S,fun Y T => e ∅ Y T⟩

omit [Fintype I] in
theorem adjacent (a : Supported w keep) (i : I) :
    energy (shiftMarks w keep i) =
      energy (w i) + 2 * mass (w i) + 1 + 3 * (keep i).toNat := by
  cases d : keep i with
  | true =>
    simp [energy,shiftMarks,combine,mass,near,d]
    ring
  | false =>
    have e := a i d
    have b : (w i).p = 0 ∧ (w i).q = 0 ∧ (w i).r = 0 := by
      unfold near at e
      omega
    simp [energy,shiftMarks,combine,mass,near,d,b.1,b.2.1,b.2.2]
    ring

end
end EPI.Quartet.Criteria
