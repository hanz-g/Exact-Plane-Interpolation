import EPI.SeamCenterMeetRatio

/-! The same normal coordinate works for both strict curves and the joint point is unique. -/
namespace EPI.Incidence.Coble.CenterMeet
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
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Torsion
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

variable {z : Fin 2 → K} {a₀ b₀ : K} {g : Plane K}
variable {D : Expansion K 11} {E : Expansion K 1}

variable {D' : Expansion K 11} {E' : Expansion K 1}
variable {R₀ U : Levels → Bin K} {U' : Levels → Bin (Geometric K)}
variable {j' r' : Bin (Geometric K)}

variable {f g₀ : Bin K} {p : K × K} {r i₀ : Fin 2}

open FastCurve
variable {y₀ : Input → PowerSeries K} {P₀ : Fin 2 → Geometric K}
variable {F₀ : H 3 K} {O : Ten → Geometric K × Geometric K}
variable {X₀ : Fin 2 → Geometric K} {u₀ : Fin 2 → K}
variable {q₀ : Bin (Geometric K)} {c : Geometric K}

variable {J₀ : Ten} {r₀ : Fin 9}

variable {π : A →+* K} {α : K →+* A} {φ : PowerSeries K →+* A}
variable [CharZero K] [IsAlgClosed K]

theorem same_ratio (V : Cover Y s)
    (l : MarkedSlice.Thick π α) (h : π.comp φ = PowerSeries.constantCoeff)
    {x : Fin 2 → A} (p : π ∘ x = 0)
    (u : eval x (MvPolynomial.map φ (whole (Y.first 1))) = 0)
    (w : eval x (MvPolynomial.map φ (whole (V.slow.first 1))) = 0) :
    ∃! t, On (Y.first 1) π φ (x,t) ∧ On (V.slow.first 1) π φ (x,t) := by
  have r := unique_ratio l h (first_off V) p u
  have b : eval 0 (residualBase (V.slow.first 1)) ≠ 0 := by
    rw [residualBase,(V.slow.first_eq 1).base]
    exact first_off V
  obtain ⟨t,j,tuniq⟩ := r
  obtain ⟨o,k,_⟩ := unique_ratio l h b p w
  have g : IsUnit (eval x (MvPolynomial.map φ (Y.first 1).base)) := by
    apply l.unit
    rw [map_value p,MvPolynomial.map_map,h]
    exact first_off V
  have d := k.2.2.1
  change eval x (MvPolynomial.map φ (V.slow.first 1).base) * o = _ at d
  rw [(V.slow.first_eq 1).base] at d
  have e : t = o := g.mul_left_cancel (j.2.2.1.trans d.symm)
  exact ⟨t,⟨j,by rw [e];exact k⟩,fun _ a => tuniq _ a.1⟩

theorem joint_unique (V : Cover Y s)
    (l : MarkedSlice.Thick π α) (h : π.comp φ = PowerSeries.constantCoeff) :
    ∃! r, On (Y.first 1) π φ r ∧ On (V.slow.first 1) π φ r := by
  obtain ⟨x,⟨p,u,w⟩,j⟩ := unique_pair V l h
  obtain ⟨t,d,k⟩ := same_ratio V l h p u w
  refine ⟨(x,t),d,?_⟩
  rintro ⟨y,o⟩ a
  have f : y = x := j y ⟨a.1.1,a.1.zero,a.2.zero⟩
  subst y
  exact Prod.ext rfl (k o a)
end
end EPI.Incidence.Coble.CenterMeet
