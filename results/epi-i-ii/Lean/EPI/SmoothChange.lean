import EPI.SmoothBounds

/-! Convert the actual unpaired changes from the normalization to tangent vectors in the kernel of the global block. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}

variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}


variable {b c : Data A} {s : Data K} {t : Data L}


open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {z : Input → K} {dx : Motion K}

variable {j' : R L} {v' : Ten → L × L} {u' : Fin 2 → L} {w' : Levels → R L}
variable {dy : Levels → R K}


theorem moving (a : Deform.Constants arc φ) (k : Center x j u w g)
    (l : Deform.Change arc φ x j u w g v' j' u' w' dy) :
    ∃ z, horizontal (base x j u w g) z = 0 ∧
      vertical (base x j u w g) z = readRows Seam.sizes dy := by
  let t : Data L := ⟨v',j',u',w',MvPolynomial.map φ ∘ g⟩
  have b : Bounded t := bound_member l.origin l.old l.line l.global
    (fun i => short_map φ (k.jets i).short)
  have h : Specializes π (base x j u w g) t :=
    ⟨l.marks,l.equation,l.vector,l.layers,fun _ => Deform.constants_coeff a _⟩
  obtain ⟨z,r⟩ := h.tangent arc k.bound b
  refine ⟨z,r.zero (old_zero l.old l.global),r.read (fun i => ?_)⟩
  rw [center_rows,center_rows]
  exact l.derivative i

theorem center_data [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) :
    ∃ (u : Fin 2 → K) (w r g : Levels → R K),
      Aligned (point e) (direction u (affine F)) ∧ Seed (point e) w r ∧
      Center (point e) (affine F) u w g := by
  obtain ⟨u,a⟩ := align e l
  obtain ⟨w,r,b⟩ := seed e
  obtain ⟨t,g,p,_⟩ := (center_iff e (Seam.node e l) a).mpr ⟨_,b⟩
  exact ⟨u,w,r,g,a,b,sextic_sections e l,b.base,t.space,p⟩

end
end EPI.Incidence.Coble.Smoothing
