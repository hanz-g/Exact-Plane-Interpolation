import EPI.SeamSplitPull

/-! The two determinants generate the unit ideal. On either open the actual layer equations split up to units. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

open MvPolynomial

variable {ρ : Bin K →+* A}

variable [CharZero K] [IsAlgClosed K] [Algebra K A] [Algebra.FiniteType K A]

theorem OnCenter.opens (p : OnCenter e D E ρ) :
    Ideal.span {baseDet e D E ρ 1 0,baseDet e D E ρ 0 1} = ⊤ := by
  apply point_span (K:=K)
  intro ψ
  obtain ⟨z,ν,w,d⟩ := p ψ
  rcases NewtonFrame.cover d with h|h
  · refine ⟨baseDet e D E ρ 1 0,Ideal.subset_span (Set.mem_insert ..),?_⟩
    change ψ.toRingHom.comp ρ _ ≠ 0
    rw [w]
    exact h
  refine ⟨baseDet e D E ρ 0 1,Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)),?_⟩
  change ψ.toRingHom.comp ρ _ ≠ 0
  rw [w]
  exact h

theorem OnCenter.separates [IsReduced A] (p : OnCenter e D E ρ)
    (d : IsUnit (baseDet e D E ρ x y)) : IsSplit e D E x y ρ := by
  apply combined (K:=K)
  intro ψ
  obtain ⟨z,ν,w,t⟩ := p ψ
  rw [w]
  apply split_point t
  rw [Good,← w]
  exact (d.map ψ).ne_zero
end
end EPI.Incidence.Coble.SplitSections
