import EPI.SeamCenter
import EPI.SeamTelescope

/-! A polynomial family of equations for every value of the displacement parameter. The central fiber is the node-division problem. -/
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

def assemble (j : R K) (h : K) (W : Fin (m+1) → R K) :=
  Bridge.atPair j (C h) (polynomial W)

def row (j f : R K) (P : K × K) (h : K) (W G : Fin (m+1) → R K) (i : Fin (m+1)) :=
  translated f (shift P ∘ W) i + adjustment j (C h) G i

structure Family (j f : R K) (P : K × K) (h : K) (W G : Fin (m+1) → R K) : Prop where
  short : ∀ i, Short (1+2*i.val) (G i)
  equations : ∀ i, row j f P h W G i ∈ markedIdeal (0,0) ^ (1+2*i.val)

theorem at_center : Family j f (0,0) 0 W G ↔ Jets j f W G := by
  have t : shift ((0,0) : K × K) ∘ W = W := by
    funext i
    rw [Function.comp_apply,unshift]
  have y (i) : row j f (0,0) 0 W G i = translated f W i - j * G i := by
    rw [row,t,adjustment,map_zero,zero_mul,zero_sub,sub_eq_add_neg]
  exact ⟨fun h i => ⟨h.short i,by rw [← y];exact h.equations i⟩,
    fun t => ⟨fun i => (t i).short,fun i => by rw [y];exact (t i).remainder⟩⟩

theorem Family.base (z : Family j f P₀ h W G) : G 0 = 0 :=
  (z.short 0).resolve_right (by simp)

theorem Family.identity (z : Family j f P₀ h W G)
    (t : shift P₀ j = j + C h * f) :
    shift P₀ (assemble j h W) = assemble j h (row j f P₀ h W G) := by
  unfold row
  rw [assemble,assemble,combine _ _ z.base,translated_eval,eval_poly]
  simp only [map_sum,map_mul,map_pow,shift_C,t,Function.comp_apply,mul_comm (C h) f]

end
end EPI.Incidence.Coble.Seam
