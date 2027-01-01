import EPI.SeamProductOrbit

/-! Classification of homogeneous solutions over any ring using the ratio, with no connectedness hypothesis. -/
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

theorem class_iff (p : Tests U r S T) (w : Lift S) (t : Root r) :
    rayClass S w = fastClass p t ↔ U.right w.1.1 w.1.2 = U.left w.1.1 w.1.2*t.1 := by
  rw [fastClass,rayClass_eq]
  constructor
  · rintro ⟨c,_,h,k⟩
    change w.1.1 = c*(direction U t.1).1 at h
    change w.1.2 = c*(direction U t.1).2 at k
    rw [h,k,scale_left,scale_right,(images U t.1).1,(images U t.1).2.1,mul_assoc]
  exact fun h => ((fast_repr p.det (fast_unique p w.2.1 w.2.2).1 _).mp h).exists

theorem fastClass_bijective (p : Tests U r S T) : Function.Bijective (fastClass p) := by
  constructor
  · intro t s h
    have k := (class_iff p ⟨direction U t.1,direction_coprime p.det _,
      (direction_fast p _).mpr t.2⟩ s).mp h
    change U.right (direction U t.1).1 (direction U t.1).2 =
      U.left (direction U t.1).1 (direction U t.1).2*s.1 at k
    rw [(images U t.1).1,(images U t.1).2.1] at k
    exact Subtype.ext (p.det.mul_left_cancel k)
  intro x
  obtain ⟨w,rfl⟩ := Quotient.exists_rep x
  obtain ⟨t,h,_⟩ := (fast_unique p w.2.1 w.2.2).2
  exact ⟨⟨t,h.1⟩,((class_iff p w _).mpr h.2).symm⟩

theorem slowClass_unique (p : Tests U r S T) (x : Orbit T) : x = slowClass p := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep x
  obtain ⟨l,k⟩ := slow_unique p w.2.1 w.2.2
  exact (rayClass_eq (p:=w) (q:=⟨pole U,pole_coprime p.det,pole_slow p⟩)).mpr
    (slow_repr p.det k l).exists

def classify (p : Tests U r S T) : Orbit S ≃ Root r :=
  (Equiv.ofBijective _ (fastClass_bijective p)).symm

theorem classify_iff (p : Tests U r S T) (w : Lift S) (t : Root r) :
    classify p (rayClass S w) = t ↔ U.right w.1.1 w.1.2 = U.left w.1.1 w.1.2*t.1 :=
  (classify p).eq_symm_apply.symm.trans (class_iff p w t)
end
end EPI.Incidence.Coble.BridgeProduct
