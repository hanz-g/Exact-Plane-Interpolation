import EPI.SeamFlatDescend

/-! These particular rings represent precisely the previously verified normal model on each face, including over nonreduced bases. -/
namespace EPI.Incidence.Coble.SeamFlat
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

variable {d₀ : Bin K} {i : Face}

theorem represent (f g d : A) (σ : A →+* B) :
    (∃! τ : Region f g d →+* B, τ.comp (descend f g d) = σ) ↔
      σ f = 0 ∧ σ g = 0 ∧ IsUnit (σ d) := by
  refine ⟨?_,fun p => descend_unique p.1 p.2.1 p.2.2⟩
  rintro ⟨τ,rfl,_⟩
  obtain ⟨a,b,k⟩ := descend_kills f g d
  simp only [RingHom.comp_apply,a,b,map_zero,true_and]
  exact k.map τ

theorem represents_face (S : Expansion K m) (d : Bin K) (i : Face)
    (ρ : Ambient K →+* A) :
    (∃! τ : OpenRing S d i →+* A,
      τ.comp (descend (space i S) (divisor i S) (denominator d)) = ρ) ↔
    ModelPoint S (baseMap ρ) (leftCoord i (ρ X)) (rightCoord i (ρ X)) ∧
      IsUnit (baseMap ρ (liftPlane d)) := by
  rw [represent,chart_eval,← and_assoc]
  unfold ModelPoint Locus ReesChange.On Vanishes
  cases i
  · rw [space,map_sub,map_mul,sub_eq_zero,eq_comm]
    simp only [leftCoord,rightCoord,mul_one]
    rfl
  rw [space,map_sub,map_mul,sub_eq_zero]
  simp only [leftCoord,rightCoord,mul_one]
  rfl

theorem by_coordinates (S : Expansion K m) (d : Bin K) (i : Face)
    (p : Plane K →+* A) (t : A) :
    (∃! τ : OpenRing S d i →+* A,
      τ.comp (descend (space i S) (divisor i S) (denominator d)) =
        Polynomial.eval₂RingHom p t) ↔
    ModelPoint S p (leftCoord i t) (rightCoord i t) ∧ IsUnit (p (liftPlane d)) := by
  have b : baseMap (Polynomial.eval₂RingHom p t) = p :=
    RingHom.ext fun _ => Polynomial.eval₂_C _ _
  have x : Polynomial.eval₂RingHom p t X = t := Polynomial.eval₂_X _ _
  rw [represents_face,b,x]
end
end EPI.Incidence.Coble.SeamFlat
