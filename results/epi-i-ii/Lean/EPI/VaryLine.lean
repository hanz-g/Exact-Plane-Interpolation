import EPI.VaryDual
import EPI.VaryRead

/-! Compute the first trace over the base ring and compare its dual and generic evaluations. It is the old line with all finite branches. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}

variable {a b : Rat K} {a' b' : Rat L}

variable {w r g y : Levels → R K} {w' r' g' y' : Levels → R L}
variable {A : Arc π} {φ : K →+* L} {df : R K}

variable {T B : Type*} [CommRing T] [CommRing B] {dx : Point K}


def rawU (t : Point T) : Bin T :=
  C 16 * (X 1^4) + C (8*t 7) * (X 0*X 1^3) +
    C (4*t 6) * (X 0^2*X 1^2) + C (2*t 5) * (X 0^3*X 1) +
    C (t 4) * (X 0^4)

def rawOld (t : Point T) : Bin T := rawU t *
  ∏ i : Pairs, (X 0 - C (contact t (Image.label i)) * X 1)

theorem raw_map (ρ : T →+* B) (t : Point T) :
    MvPolynomial.map ρ (rawOld t) = rawOld (ρ ∘ t) := by
  simp [rawOld,rawU,contact,map_ofNat]

theorem raw_U (x : Point K) : rawU x = U x := by
  simp only [rawU,U,map_ofNat,map_mul]
  ring

theorem raw_old (x : Point K) : rawOld x = old x 1 0 := by
  rw [rawOld,raw_U,old,← product_linear]
  simp [Cusp.linear,Cusp.spot,branch,vanishAt]

theorem dual_u (t : Point (D K)) : dual K (rawU t) = movingU t := by
  have h (p : Bin K) : Bridge.fixed p = realHom K p := rfl
  have u (c : D K) : dc c = constantHom K c := rfl
  simp only [rawU,movingU,map_add,map_mul,dual_C,map_pow,dual_X,h,u]

theorem dual_old (t : Point (D K)) :
    dual K (rawOld t) = movingOld t := by
  rw [rawOld,map_mul,dual_u,map_prod]
  simp only [map_sub,map_mul,dual_C,dual_X,movingOld,movingFinite,branchFactor]

theorem ruled_fixed (x : Point K) : ruled x 0 = Bridge.fixed (seam x) := by
  have t : movingAxis (0:K) = realHom K (axis K) := by
    rw [movingAxis,map_zero,zero_mul];rfl
  have a (i) : Bridge.fiber 0 (parameters x i) =
      realHom K (conic K - C (parameters x i) * axis K) := by
    rw [Bridge.fiber,t,map_sub,map_mul]
    rfl
  rw [ruled]
  simp_rw [a]
  rw [← map_prod]
  exact (map_mul (realHom K) _ _).symm

theorem variation_zero (x dx : Point K) :
    (variation x dx 0).val = (movingOld (vary x dx)).snd := by
  simp [variation,errorFast,ruled_fixed,Bridge.fixed]

end
end EPI.Incidence.Coble.Deform
