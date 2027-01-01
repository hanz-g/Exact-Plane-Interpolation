import EPI.SeamLocalDiskOutside

/-! The normal ratio on the old chart is recovered uniquely by dividing by a unit, including over nonreduced test rings. -/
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

variable {σ : A →+* B} {τ : B →+* K}

theorem recover (l : Thick ρ al) (k : ρ h = 0)
    (u : eval z (MvPolynomial.map ρ J) ≠ 0)
    (p : ρ ∘ x = z) (e : eval x (original J D h) = 0) :
    ∃! v, SeamPoint ρ z J D h x v := by
  have q : IsUnit (eval x J) := l.unit _ (by rw [map_value p];exact u)
  obtain ⟨b,r⟩ := isUnit_iff_exists_inv.mp q
  have t : eval x J * (b*h) = h := by rw [← mul_assoc,r,one_mul]
  rw [original,seam_factor D x t] at e
  exact ⟨b*h,⟨p,by rw [map_mul,k,mul_zero],t,
    (q.pow m).mul_left_cancel (e.trans (mul_zero _).symm)⟩,
    fun _ s => q.mul_left_cancel (s.2.2.1.trans t.symm)⟩

def oldProjection (i : Fin 2) (p : NodeLocal.Points ρ z J D h) : Lift ρ (z i) :=
  ⟨p.val.1 i,congrFun p.property.1 i⟩

theorem old_bijective (l : Thick ρ al) (k : ρ h = 0)
    (u : eval z (MvPolynomial.map ρ J) ≠ 0)
    (g₀ : eval z (MvPolynomial.map ρ (D 0)) = 0) (b : good z i (MvPolynomial.map ρ (D 0))) :
    Function.Bijective (oldProjection (ρ:=ρ) (z:=z) (J:=J) (D:=D) (h:=h) i) := by
  constructor
  · rintro ⟨⟨x,v⟩,p⟩ ⟨⟨y,w⟩,q⟩ f
    have j := old_slice l k (show ρ (y i) = z i from congrFun q.1 i) u g₀ b
    have r : x = y := j.unique ⟨p.1,over_zero p,congrArg Subtype.val f⟩ ⟨q.1,over_zero q,rfl⟩
    subst x
    exact Subtype.ext (Prod.ext rfl ((recover l k u q.1 (over_zero q)).unique p q))
  rintro ⟨a,s⟩
  obtain ⟨x,⟨p,e,o⟩,_⟩ := old_slice l k s u g₀ b
  obtain ⟨v,d,_⟩ := recover l k u p e
  exact ⟨⟨(x,v),d⟩,Subtype.ext o⟩

theorem old_disk (l : Thick ρ al) (k : ρ h = 0)
    (r : RegularAt z (MvPolynomial.map ρ J) (MvPolynomial.map ρ ∘ D))
    (u : eval z (MvPolynomial.map ρ J) ≠ 0)
    (g₀ : eval z (MvPolynomial.map ρ (D 0)) = 0) :
    ∃ i, ∃ f : NodeLocal.Points ρ z J D h ≃ Lift ρ (z i), ∀ q, (f q).val = q.val.1 i := by
  obtain ⟨i,b⟩ := good_exists r.leading g₀
  exact ⟨i,Equiv.ofBijective _ (old_bijective l k u g₀ b),fun _ => rfl⟩

end
end EPI.Incidence.Coble.LocalDisk
