import EPI.SeamProductCover

/-! The very same smoothing and its 23 surface charts realize the split normal components. -/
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
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

open MvPolynomial

variable {D' : Expansion K 11} {E' : Expansion K 1} {m n : ℕ} {H : Expansion K m}
variable {ρ ξ : Bin K →+* A} {x' y' : K} {α β u t a b k : A}

variable [CharZero K]

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
variable {bad : (Fin 2 → K) → Prop} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable [IsAlgClosed K]

structure Products (V : Cover Y s) : Prop where
  plane : ∀ j, Covered e (swift V j) (gentle V j) (excluded e j)
  first : ∀ i, Covered e (Y.first i) (V.slow.first i) (omitted e (site (point e) 0) i)
  old : ∀ r i, Covered e (Y.old r i) (V.slow.old r i)
    (omitted e (site (point e) (indexOf r)) i)

theorem products (a : Bases V) (b : Splice.Atlas V) : Products V :=
  ⟨fun j => covered (a.plane j) (b.plane j),
    fun i => covered (a.first i) (b.first i),fun r i => covered (a.old r i) (b.old r i)⟩

theorem geometric_products (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ Products V := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,a⟩ := geometric_split e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,products a (Splice.splice c.toMarkChanges)⟩

theorem complex_products :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ Products V := geometric_products _
end
end EPI.Incidence.Coble.BridgeProduct
