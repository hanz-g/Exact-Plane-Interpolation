import EPIEllipticTateLineScalarSwap

/-! Vanishing of the numerator recovers every input, including its values on the exceptional orbit. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

variable {n : ℕ} {x : ℤ} {r : Kˣ} {B : Fin (n+1) → Kˣ → K}

open Homogeneous
variable {N : ℕ} {v : Fin (n+1) → Kˣ → K}


theorem Inputs.recover (h : Inputs hq p a N v) (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0)
    (e : TateLine.numerator q p v = 0) : v = 0 := by
  obtain ⟨s,hs⟩ := det_away hq hp h₂
  funext i
  obtain ⟨hd,f,hf⟩ := h.double i
  have k : f = 0 := by
    apply separates (sq_lt hq) hd _ s
    intro z hz
    have t : ev z (-left q 1) * ev z (right q p) -
        ev z (-right q 1) * ev z (left q p) ≠ 0 := by
      change -left q 1 z * right q p z - -right q 1 z * left q p z ≠ 0
      rw [show -left q 1 z * right q p z - -right q 1 z * left q p z = -det q p z by unfold det;ring]
      exact neg_ne_zero.mpr (hs z hz)
    rw [hf]
    exact form_zero_of_change (ev z) v _ _ _ _ t
      (fun j => by change TateLine.numerator q p v j z = 0;rw [e];rfl) i
  funext z
  rw [← hf,k,map_zero]
  rfl

theorem Inputs.mirrored (h : Inputs hq p a N v) (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0)
    {m : Fin (n+1) → Kˣ} (f : ∀ i, Represents (sq_lt hq) (m i) d (B i))
    (w : ∀ i z, TateLine.numerator q p v i z = det q p z^n * B i z) :
    ∃ A, (∀ i, Expansion (sq_lt hq) (m i) d (B i) (A i)) ∧
      Mirrored q (p^n/a) ((n:ℤ)-N) A :=
  after_division hq hp h₂ f h.swap w

end
end EPI.Elliptic.TateLine
