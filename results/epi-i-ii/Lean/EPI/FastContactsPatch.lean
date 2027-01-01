import EPI.FastContactsAttach

/-! A labelled node in the integral equation of a specific geometric strict transform. The identification remembers both the precise normal ruling and the old component. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

variable {q₀ : Bin K} {r₀ s₀ : K} {k₀ k₁ : K} {j₀ j₁ : Fin 11}

variable {M : Frame K} {ν : Fin 2 → K}

variable {α β γ : Label} {S : Expansion K 11}

def specialBase (S : Expansion K 11) := MvPolynomial.map PowerSeries.constantCoeff S.base
def specialLayers (S : Expansion K 11) := MvPolynomial.map PowerSeries.constantCoeff ∘ S.layer
def genericEquation (S : Expansion K 11) :=
  MvPolynomial.map (genericMap K) (NodeLocal.assembled S.base S.layer)

def Attached (x : Point K) (S : Expansion K 11) (z : Fin 2 → K) (α : Label) :=
  AtContact PowerSeries.constantCoeff z S.base S.layer ∧
    ∃ M, Ruling x (parameterAt x α) (fiberAt z (specialLayers S)) M

theorem realized (t : Realizes S f W q) :
    specialBase S = f ∧ specialLayers S = W ∧ genericEquation S = q :=
  ⟨t.1,funext t.2.1,t.2.2⟩

theorem attached_of (t : Realizes S f W q) (p : NodeLocal.Contact z f (W 0))
    (r : ∃ M, Ruling x₀ (parameterAt x₀ α) (fiberAt z W) M) :
    Attached x₀ S z α := by
  refine ⟨t.contact p,?_⟩
  rw [(realized t).2.1]
  exact r

theorem Attached.attachments (p : Attached x₀ S z α) (o : Marked.Open x₀)
    (d : EPI.Incidence.value Marked.system x₀ = 0) :
    ∃ M, Ruling x₀ (parameterAt x₀ α) (fiberAt z (specialLayers S)) M ∧
      ∀ j : Fin 11, Hit x₀ M 1 0 j ↔ OnBridge j α := by
  obtain ⟨M,k⟩ := p.2
  exact ⟨M,k,k.by_label o d⟩

theorem Attached.disk {ρ : A →+* K} {al : K →+* A}
    (p : Attached x₀ S z α) (l : MarkedSlice.Thick ρ al) :
    ∃ e : Total ρ al z S.base S.layer ≃ Parameters ρ, ∀ x,
      (e x).val = totalCoordinates x ∧
        x.val.1 PowerSeries.X = (e x).val.1 * (e x).val.2 := total_disk l p.1

end
end EPI.Incidence.Coble.FastContacts
