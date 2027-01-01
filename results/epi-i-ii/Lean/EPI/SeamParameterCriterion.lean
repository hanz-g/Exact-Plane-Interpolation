import EPI.SeamParameterGraph

/-! Descent of both graph presentations to arbitrary reduced finite type ground algebras. -/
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

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsReduced A]

theorem criterion (g : Graph G) (t : IsUnit (ρ G.t)) :
    Left G ρ (σ Polynomial.X) ↔ Right G ρ σ := by
  constructor
  · rintro ⟨a,b,c⟩
    have q (ψ : A →ₐ[K] K) := (reflect (σ:=σ) g t ψ).mp
      ⟨by rw [a,map_zero],b.map ψ,by rw [c]⟩
    exact ⟨point_unit (K:=K) (fun ψ => (q ψ).1),fun i =>
      point_equal (K:=K) (fun ψ => (q ψ).2 i)⟩
  rintro ⟨a,b⟩
  have q (ψ : A →ₐ[K] K) := (reflect (σ:=σ) g t ψ).mpr
    ⟨a.map ψ,fun i => congrArg ψ (b i)⟩
  exact ⟨point_zero (K:=K) (fun ψ => (q ψ).1),
    point_unit (K:=K) (fun ψ => (q ψ).2.1),point_equal (K:=K) (fun ψ => (q ψ).2.2)⟩
end
end EPI.Incidence.Coble.ParameterOpen
