import EPI.SeamNodeLocalFree

/-! A functorial formal two-dimensional disk with thickness exactly one. On its free coordinates the original parameter is the product, with no change of base. -/
namespace EPI.Incidence.Coble.NodeLocal
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {n : ℕ} {σ ψ : PowerSeries K →+* A} {h : A}

variable {m : ℕ} {J : Bin (PowerSeries K)} {D : Fin (m+1) → Bin (PowerSeries K)}

variable {τ : B →+* K} {bl : K →+* B} {φ : A →+* B}

theorem total_disk (l : Thick ρ al) (t : AtContact PowerSeries.constantCoeff z J D) :
    ∃ e : Total ρ al z J D ≃ Parameters ρ, ∀ p,
      (e p).val = totalCoordinates p ∧ p.val.1 PowerSeries.X = (e p).val.1 * (e p).val.2 := by
  let f : Total ρ al z J D → Parameters ρ := fun p => ⟨totalCoordinates p,coords_small t p⟩
  have b : Function.Bijective f := by
    constructor
    · intro p q v
      exact total_injective l t (congrArg Subtype.val v)
    · rintro ⟨⟨u,v⟩,a,b⟩
      obtain ⟨p,s⟩ := total_onto l t a b
      exact ⟨p,Subtype.ext s⟩
  exact ⟨Equiv.ofBijective f b,fun p => ⟨rfl,parameter_eq p⟩⟩

def transport (r : τ.comp φ = ρ) (b : φ.comp al = bl) (p : Total ρ al z J D) :
    Total τ bl z J D := by
  let σ := p.val.1
  refine ⟨(φ.comp σ,φ ∘ p.val.2.1,φ p.val.2.2),?_,?_,?_⟩
  · rw [RingHom.comp_assoc,show σ.comp PowerSeries.C = al from p.property.1,b]
  · rw [← RingHom.comp_assoc,r]
    exact p.property.2.1
  have q := point_map r p.property.2.2
  have d : MvPolynomial.map φ ∘ (MvPolynomial.map σ ∘ D) =
      MvPolynomial.map (φ.comp σ) ∘ D := by
    funext j
    simp only [Function.comp_apply,MvPolynomial.map_map]
  rw [show p.val.1 = σ from rfl,MvPolynomial.map_map,d] at q
  exact q

theorem total_natural (r : τ.comp φ = ρ) (b : φ.comp al = bl) (p : Total ρ al z J D) :
    totalCoordinates (transport r b p) =
      (φ (totalCoordinates p).1,φ (totalCoordinates p).2) := by
  refine Prod.ext ?_ rfl
  change eval (φ ∘ p.val.2.1) (MvPolynomial.map (φ.comp p.val.1) J) =
    φ (eval p.val.2.1 (MvPolynomial.map p.val.1 J))
  rw [MvPolynomial.map_eval,MvPolynomial.map_map]

end
end EPI.Incidence.Coble.NodeLocal
