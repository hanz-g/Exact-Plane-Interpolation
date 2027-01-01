import EPI.BridgeScalars

/-! Recover the bridge polynomial from the normalized adjugate. The argument is uniform in the number of pairs. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}

def generated (s q : Bin K) (m : ℕ) (F : Bin (Bin K)) : Prop :=
  ∃ P : Bin K, P.IsHomogeneous m ∧ F = change s q (MvPolynomial.map C P)

def regular (s q : Bin K) (m : ℕ) (F : Bin (Bin K)) : Prop :=
  ∀ a b : K, s ^ (2*m) ∣ atPair (C a) (C b) (change s (-q) F)

variable [Infinite K]

omit [Infinite K] in
theorem generated.regular (h : generated s q m F) : regular s q m F := by
  obtain ⟨P,l,rfl⟩ := h
  intro a b
  rw [cancel_change (l.map C),map_mul,pair_const]
  exact dvd_mul_right _ _

theorem recover (u v : K) (hs : s.IsHomogeneous 2) (y : atPair u v s = 1)
    (h : F.IsHomogeneous m)
    (l : ∀ a b : K, (atPair (C a) (C b) (change s (-q) F)).IsHomogeneous (4*m))
    (d : regular s q m F) :
    F = change s q (MvPolynomial.map C (MvPolynomial.map (atPair u v) (change s (-q) F))) := by
  have z : s ≠ 0 := fun p => zero_ne_one ((map_zero _).symm.trans (p ▸ y))
  have t : (s^(2*m)).IsHomogeneous (4*m) := by
    simpa only [← mul_assoc,show (2:ℕ)*2=4 by rfl] using hs.pow (2*m)
  have a := descend u v t (pow_ne_zero _ z) (by rw [map_pow,y,one_pow]) l d
  have b := congrArg (change s q) a
  have e := cancel_change h s (-q)
  rw [neg_neg] at e
  rw [e,map_mul,show change s q (C (s^(2*m))) = C (s^(2*m)) by simp [change,plug]] at b
  exact mul_left_cancel₀ (fun r => pow_ne_zero (2*m) z ((C_injective _ _) (r.trans (map_zero _).symm))) b

theorem inverse_criterion (u v : K) (hs : s.IsHomogeneous 2) (y : atPair u v s = 1)
    (h : F.IsHomogeneous m)
    (l : ∀ a b : K, (atPair (C a) (C b) (change s (-q) F)).IsHomogeneous (4*m)) :
    generated s q m F ↔ regular s q m F :=
  ⟨generated.regular,fun d =>
    ⟨_,(change_hom s (-q) h).map _,recover u v hs y h l d⟩⟩

end
end EPI.Incidence.Coble.Bridge
