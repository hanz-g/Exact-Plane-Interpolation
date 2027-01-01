import EPIEllipticOrbitBijection

/-! Grouped frequencies on the symmetric square. The constant mode occurs only once. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S] {d j : ℕ}

def tracePoly (x : R) : ℕ → R
  | 0 => 2
  | 1 => x
  | k+2 => x * tracePoly x (k+1) - tracePoly x k

def grouped (x : R) (d : ℕ) : R := if d = 0 then 1 else tracePoly x d

theorem tracePoly_map (f : R →+* S) (x : R) (d : ℕ) :
    f (tracePoly x d) = tracePoly (f x) d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [tracePoly,map_ofNat]
  | one => simp [tracePoly]
  | more k a b => simp [tracePoly,map_sub,a,b]

theorem grouped_map (f : R →+* S) (x : R) (d : ℕ) :
    f (grouped x d) = grouped (f x) d := by simp [grouped,apply_ite f,tracePoly_map]

theorem tracePoly_calc {s t : R} (h : s*t=1) (d : ℕ) :
    tracePoly (s+t) d = s^d + t^d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [tracePoly,one_add_one_eq_two]
  | one => simp [tracePoly]
  | more k a b =>
    rw [tracePoly,a,b,pow_succ s (k+1),pow_succ t (k+1),pow_succ s k,pow_succ t k]
    linear_combination (s^k+t^k)*h

theorem grouped_calc {s t : R} (h : s*t=1) (d : ℕ) :
    grouped (s+t) d = if d=0 then 1 else s^d+t^d := by rw [grouped,tracePoly_calc h]

def jet (ξ : R) (d j : ℕ) : R := (grouped (X+C ξ) d).coeff j

theorem jet_map (f : R →+* S) (ξ : R) (d j : ℕ) :
    f (jet ξ d j) = jet (f ξ) d j := by
  rw [jet,jet,← coeff_map]
  have e := grouped_map (mapRingHom f) (X+C ξ) d
  change (grouped (X+C ξ) d).map f = grouped ((X+C ξ).map f) d at e
  rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C] at e
  rw [e]

theorem jet_taylor (ξ : R) (d j : ℕ) :
    jet ξ d j = (hasseDeriv j (grouped X d)).eval ξ := by
  have e := grouped_map (taylorAlgHom ξ).toRingHom X d
  rw [← taylor_coeff]
  change taylor ξ (grouped X d) = grouped (taylor ξ X) d at e
  rw [taylor_X] at e
  rw [e,jet]

end
end EPI.Elliptic
