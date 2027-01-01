import EPI.SeamParameterFinite

/-! Center and parameter opens on the same smoothing, including the two finite source coverings. -/
namespace EPI.Incidence.Coble.ParameterOpen
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open MvPolynomial Image EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.PlaneBlowup
variable {K A B : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {z w : Fin 2 → K} {a : K}
variable {G : Piece K} {ρ : H 2 K →ₐ[K] A} {σ : Polynomial K →ₐ[K] A}

open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.NodeLocal
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {D : Expansion K 11}
variable {Q : Quartics (point e)} {s : PatchIndex} {i k : Fin 2} {p t : H 2 K}
variable {E : Expansion K 1}
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.FastContacts
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
variable [CharZero K] [IsAlgClosed K]

structure Resolution (V : LocalDisk.Cover Y f) : Prop extends Atlas V where
  source : ∀ Q : Quartics (point e), ∀ i,
    Ideal.span (Set.range (generator V Q i)) = ⊤

theorem resolve (g : BridgeProduct.Products V) : Resolution V :=
  ⟨atlas g, source_span (atlas g)⟩

theorem geometric_resolution (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ Resolution V := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,a⟩ := BridgeProduct.geometric_products e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,resolve a⟩

theorem complex_resolution :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ Resolution V := geometric_resolution _
end
end EPI.Incidence.Coble.ParameterOpen
