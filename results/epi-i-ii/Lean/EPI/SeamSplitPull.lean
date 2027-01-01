import EPI.SeamSplitActual

/-! Pull the equations to an arbitrary base, or detect splitting on the K-points of a reduced finite type algebra. -/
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

theorem pull (p : IsSplit e D E x y ρ) (σ : A →+* B) : IsSplit e D E x y (σ.comp ρ) := by
  have k := Separates.map p σ
  rw [MvPolynomial.map_map,MvPolynomial.map_map] at k
  exact k

theorem combined [IsAlgClosed K] [Algebra K A] [Algebra.FiniteType K A] [IsReduced A]
    (l : ∀ ψ : A →ₐ[K] K, IsSplit e D E x y (ψ.toRingHom.comp ρ)) : IsSplit e D E x y ρ := by
  apply of_points (K:=K)
  intro ψ
  rw [MvPolynomial.map_map,MvPolynomial.map_map]
  exact l ψ

def OnCenter (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    [Algebra K A] (ρ : Bin K →+* A) :=
  ∀ ψ : A →ₐ[K] K, ∃ z ν, ψ.toRingHom.comp ρ = eval z ∧ Located e D E z ν

def baseDet (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (ρ : Bin K →+* A) (x y : K) := ρ (NewtonFrame.chart e D E x y).det

theorem OnCenter.pull [Algebra K A] [Algebra K B]
    (p : OnCenter e D E ρ) (σ : A →ₐ[K] B) : OnCenter e D E (σ.toRingHom.comp ρ) :=
  fun ψ => p (ψ.comp σ)
end
end EPI.Incidence.Coble.SplitSections
