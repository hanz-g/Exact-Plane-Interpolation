import EPI.SeamLocalDiskOverlap

/-! Every represented special point has either one relative formal parameter or the node chart with the given smoothing parameter. -/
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

def RelativeDisk (ρ : A →+* K) (z : Fin 2 → K) (U : Type*) (f : U → Fin 2 → A) :=
  ∃ i, ∃ e : U ≃ Lift ρ (z i), ∀ p, (e p).val = f p i

theorem seam_cases (l : Thick ρ al) (k : ρ h = 0)
    (r : RegularAt z (MvPolynomial.map ρ J) (MvPolynomial.map ρ ∘ D))
    (p : SeamPoint ρ z J D h x v) :
    (eval z (MvPolynomial.map ρ J) = 0 ∧ AtContact ρ z J D ∧
      Nonempty (NodeLocal.Points ρ z J D h ≃ NodeLocal.Node ρ h)) ∨
    (eval z (MvPolynomial.map ρ J) ≠ 0 ∧
      RelativeDisk ρ z (NodeLocal.Points ρ z J D h) (fun y => y.val.1)) := by
  have d := seam_special p
  by_cases b : eval z (MvPolynomial.map ρ J) = 0
  · have t : AtContact ρ z J D := ⟨b,d,independent_iff.mpr (r.transverse b d)⟩
    exact .inl ⟨b,t,⟨equivalence l t h⟩⟩
  exact .inr ⟨b,old_disk l k r b d⟩

theorem bridge_smooth (l : Thick ρ al) (k : ρ h = 0)
    (r : RegularAt z (MvPolynomial.map ρ J) (MvPolynomial.map ρ ∘ D))
    (p : FinitePoint ρ z t J D h x u) :
    RelativeDisk ρ z (FinitePoints ρ z t J D h) (fun y => y.val.1) := by
  obtain ⟨a,b⟩ := bridge_special k p
  exact finite_disk l k r a b

theorem regular.map {T : Expansion K m} {φ : PowerSeries K →+* A} (r : regular T z)
    (d : ρ.comp φ = PowerSeries.constantCoeff) :
    RegularAt z (MvPolynomial.map ρ (MvPolynomial.map φ T.base))
      (MvPolynomial.map ρ ∘ (MvPolynomial.map φ ∘ T.layer)) := by
  rw [(base_rows T d).1,(base_rows T d).2]
  exact r

end
end EPI.Incidence.Coble.LocalDisk
