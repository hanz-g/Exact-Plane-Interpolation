import EPI.SeamLocalDiskLift

/-! Finite bridge points are a relative formal disk. The coordinate is an original plane coordinate independent of the test ring. -/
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

theorem finite_bijective (l : Thick ρ al) (k : ρ h = 0)
    (b : good z i (MvPolynomial.map ρ J)) (d : SimpleFinite (fiberAt z (MvPolynomial.map ρ ∘ D)))
    (e : eval z (MvPolynomial.map ρ J) = 0)
    (p : atPair t 1 (fiberAt z (MvPolynomial.map ρ ∘ D)) = 0) :
    Function.Bijective (baseProjection (ρ:=ρ) (z:=z) (t:=t) (J:=J) (D:=D) (h:=h) i) := by
  constructor
  · rintro ⟨⟨x,u⟩,q⟩ ⟨⟨y,v⟩,r⟩ H
    have g : x i = y i := congrArg Subtype.val H
    have j := sliced l k (show ρ (y i) = z i from congrFun r.1 i) b d e p
    exact Subtype.ext (pair_inj g (j.unique (finite_slice q g) (finite_slice r rfl)))
  rintro ⟨a,q⟩
  obtain ⟨y,⟨w,g,f⟩,_⟩ := sliced l k q b d e p
  exact ⟨⟨(_,y 0),finite_unslice q w g f⟩,Subtype.ext (graft_left ..)⟩

theorem finite_disk (l : Thick ρ al) (k : ρ h = 0)
    (r : RegularAt z (MvPolynomial.map ρ J) (MvPolynomial.map ρ ∘ D))
    (e : eval z (MvPolynomial.map ρ J) = 0)
    (p : atPair t 1 (fiberAt z (MvPolynomial.map ρ ∘ D)) = 0) :
    ∃ i, ∃ f : FinitePoints ρ z t J D h ≃ Lift ρ (z i), ∀ q, (f q).val = q.val.1 i := by
  obtain ⟨i,b⟩ := good_exists r.base e
  exact ⟨i,Equiv.ofBijective _ (finite_bijective l k b (r.finite e) e p),fun _ => rfl⟩

theorem finite_image (q : FinitePoint ρ z t J D h x u) :
    eval x (atPair J (C h) (Seam.polynomial D)) = 0 := by
  rw [bridge_factor D x q.2.2.1,q.2.2.2,mul_zero]

end
end EPI.Incidence.Coble.LocalDisk
