import EPI.SeamProductPoints

/-! Unimodular solutions in homogeneous coordinates modulo unit scaling. -/
namespace EPI.Incidence.Coble.BridgeProduct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.ProjectiveRows
open Polynomial Bridge
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K] {e : FieldOfDefinition →+* K}
variable {ι : Type*} [Fintype ι] {f : ι → A} {i j : ι} {σ : A →+* B}

variable {U V : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}
variable {a b c d u v x y : A}

abbrev Lift (S : Bin A) :=
  {p : A × A // IsCoprime p.1 p.2 ∧ atPair p.1 p.2 S = 0}

def orbit (S : Bin A) : Setoid (Lift S) where
  r p q := ∃ c, Scales c p.1.1 p.1.2 q.1
  iseqv := by
    refine ⟨fun p => ⟨1,isUnit_one,(one_mul _).symm,(one_mul _).symm⟩,?_,?_⟩
    · rintro p q ⟨c,h,i,j⟩
      obtain ⟨t,u⟩ := isUnit_iff_exists_inv.mp h
      rw [mul_comm] at u
      refine ⟨t,IsUnit.of_mul_eq_one _ u,?_,?_⟩
      · rw [i,← mul_assoc,u,one_mul]
      rw [j,← mul_assoc,u,one_mul]
    rintro p q r ⟨c,h,i,j⟩ ⟨d,k,l,m⟩
    exact ⟨c*d,h.mul k,by rw [i,l,mul_assoc],by rw [j,m,mul_assoc]⟩

abbrev Orbit (S : Bin A) := Quotient (orbit S)

def rayClass (S : Bin A) (w : Lift S) : Orbit S := Quotient.mk _ w

theorem rayClass_eq {p q : Lift S} :
    rayClass S p = rayClass S q ↔ ∃ c, Scales c p.1.1 p.1.2 q.1 :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ (orbit S) p q h⟩

def fastClass (p : Tests U r S T) (x : Root r) : Orbit S :=
  rayClass S ⟨direction U x.1,direction_coprime p.det _,(direction_fast p _).mpr x.2⟩

def slowClass (p : Tests U r S T) : Orbit T :=
  rayClass T ⟨pole U,pole_coprime p.det,pole_slow p⟩
end
end EPI.Incidence.Coble.BridgeProduct
