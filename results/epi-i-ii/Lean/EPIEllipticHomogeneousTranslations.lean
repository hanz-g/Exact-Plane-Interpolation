import EPIEllipticHomogeneousCovariance

/-! The affine translation at X = 1 determines a homogeneous change at every pair of arguments over an arbitrary ring. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}

open Polynomial

variable {v : Fin (n+1) → S} {l r b c : S}


theorem form_translated (v w : Fin (n+1) → S)
    (e : form (C.comp (RingHom.id S)) v 1 X = form (C.comp (RingHom.id S)) w 1 (X+1))
    (φ : S →+* R) (x y : R) : form φ v x y = form φ w x (y+x) := by
  have k : v = changeBasis 1 1 1 0 w := by
    apply _root_.funext
    intro i
    refine form_ext (RingHom.id S) (RingHom.id S) v (changeBasis 1 1 1 0 w) ?_ i
    rw [form_change,e]
    simp [add_comm]
  rw [k,form_change]
  simp [add_comm]

theorem form_transfer (v : Fin (n+1) → S) (φ : S →+* R)
    {T : Type*} [CommRing T] (ψ : R →+* T) (x y : T) :
    form (ψ.comp φ) v x y = form ψ (fun i => φ (v i)) x y := rfl

theorem change_transfer (φ : S →+* R) (l r b c : S) (v : Fin (n+1) → S) :
    (fun i => φ (changeBasis l r b c v i)) =
      changeBasis (φ l) (φ r) (φ b) (φ c) (fun i => φ (v i)) := by
  funext i
  refine form_ext (RingHom.id R) (RingHom.id R)
    (fun i => φ (changeBasis l r b c v i)) (changeBasis (φ l) (φ r) (φ b) (φ c) (fun i => φ (v i))) ?_ i
  rw [show (C.comp (RingHom.id R)) = C by rfl,← form_transfer,form_change,form_change]
  rfl

end
end EPI.Elliptic.Homogeneous
