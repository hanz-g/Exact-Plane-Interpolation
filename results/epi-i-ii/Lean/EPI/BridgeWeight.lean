import EPI.BridgeInverse

/-! The two local divisibility tests are a single congruence at the product of the endpoint axes. Clear the denominator q before testing the translated first variable. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}

def weighted (s q : Bin K) (m : ℕ) (F : Bin (Bin K)) : Prop :=
  ∀ a b : Bin K, s ^ (2*m) ∣ atPair (s*(s*q*a-b)) (q*b) F

theorem weighted.regular (z : IsRelPrime s q) (h : F.IsHomogeneous m)
    (t : weighted s q m F) : regular s q m F := by
  intro a b
  have w := t (C b) (s*q*C b-q^2*C a)
  have p : (change s (-q) F).IsHomogeneous m := change_hom _ _ h
  apply (z.pow (m:=2*m) (n:=2*m)).dvd_of_dvd_mul_left
  rw [pow_mul q,← pair_scale p,pair_change]
  convert w using 3 <;> ring

theorem generated.weighted (t : generated s q m F) : weighted s q m F := by
  obtain ⟨P,l,rfl⟩ := t
  intro a b
  rw [pair_change,
    show s*(s*(s*q*a-b)) = s^2*(s*q*a-b) by ring,
    show s*(q*b)+q*(s*(s*q*a-b)) = s^2*(q^2*a) by ring,
    pair_scale (l.map C),pow_mul]
  exact dvd_mul_right _ _

theorem weighted_criterion [Infinite K] (u v : K) (hs : s.IsHomogeneous 2) (y : atPair u v s = 1)
    (z : IsRelPrime s q) (h : F.IsHomogeneous m)
    (l : ∀ a b : K, (atPair (C a) (C b) (change s (-q) F)).IsHomogeneous (4*m)) :
    weighted s q m F ↔ generated s q m F :=
  ⟨fun t => (inverse_criterion u v hs y h l).mpr (t.regular z h),generated.weighted⟩

end
end EPI.Incidence.Coble.Bridge
