import EPI.SeamLocalDiskDirections

/-! Exact change of the two normal charts, including over nonreduced rings. The reciprocal ratio transports both equations. -/
namespace EPI.Incidence.Coble.LocalDisk
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.NodeLocal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {m : ℕ} {J : Bin A} {D : Fin (m+1) → Bin A}
variable {h u v : A}

variable {i : Fin 2} {t r : K} {s : A} {E : Fin (m+1) → Bin K}

def OldChart (J : Bin A) (D : Fin (m+1) → Bin A) (h : A) (x : Fin 2 → A) (v : A) :=
  eval x J * v = h ∧ eval x (layerValue D 1 v) = 0

def BridgeChart (J : Bin A) (D : Fin (m+1) → Bin A) (h : A) (x : Fin 2 → A) (u : A) :=
  h*u = eval x J ∧ eval x (layerValue D u 1) = 0

theorem reciprocal (r : u * v = 1) (D : Fin (m+1) → Bin A) :
    layerValue D u 1 = C (u^m) * layerValue D 1 v := by
  have d := layer_scale D u 1 v
  rwa [mul_one,r] at d

theorem bridge_from_old (p : OldChart J D h x v) (r : u * v = 1) : BridgeChart J D h x u := by
  refine ⟨?_,?_⟩
  · rw [← p.1,mul_assoc,mul_comm v,r,mul_one]
  rw [reciprocal r,map_mul,p.2,mul_zero]

theorem old_from_bridge (p : BridgeChart J D h x u) (r : u * v = 1) : OldChart J D h x v := by
  refine ⟨by rw [← p.1,mul_assoc,r,mul_one],?_⟩
  have k := layer_scale D v u 1
  rw [mul_comm v,r,mul_one] at k
  rw [k,map_mul,p.2,mul_zero]

theorem overlap (r : u * v = 1) :
    OldChart J D h x v ↔ BridgeChart J D h x u :=
  ⟨fun p => bridge_from_old p r,fun p => old_from_bridge p r⟩

theorem old_cover (l : Thick ρ al) (c : ρ ∘ x = z) (p : OldChart J D h x v) :
    SeamPoint ρ z J D h x v ∨
    ∃ u, u*v = 1 ∧ FinitePoint ρ z (ρ u) J D h x u := by
  by_cases d : ρ v = 0
  · exact .inl ⟨c,d,p⟩
  obtain ⟨u,a⟩ := isUnit_iff_exists_inv.mp (l.unit _ d)
  rw [mul_comm] at a
  exact .inr ⟨u,a,c,rfl,bridge_from_old p a⟩

theorem seam_special (p : SeamPoint ρ z J D h x v) :
    eval z (MvPolynomial.map ρ (D 0)) = 0 := by
  have w := congrArg ρ p.2.2.2
  rwa [map_value p.1,at_zero D p.2.1,map_zero] at w

theorem bridge_special (k : ρ h = 0) (p : FinitePoint ρ z t J D h x u) :
    eval z (MvPolynomial.map ρ J) = 0 ∧ atPair t 1 (fiberAt z (MvPolynomial.map ρ ∘ D)) = 0 := by
  have a := congrArg ρ p.2.2.1
  have b := congrArg ρ p.2.2.2
  rw [map_mul,k,zero_mul,map_value p.1] at a
  rw [map_value p.1,layer_map,p.2.1,map_one,layer_eval,map_zero] at b
  exact ⟨a.symm,b⟩

end
end EPI.Incidence.Coble.LocalDisk
