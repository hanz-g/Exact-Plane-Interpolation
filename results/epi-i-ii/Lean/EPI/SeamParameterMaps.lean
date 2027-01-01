import EPI.SeamParameterCriterion

/-! Actual algebra homomorphisms in both directions, with their actions on coordinates. -/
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

variable [IsAlgClosed K]

theorem line_graph (g : Graph G) : Left G (push G) (value G) :=
  (criterion (σ:=line G) g (further_unit G)).mpr
    ⟨den_unit G,fun i => (fraction G i).symm⟩

theorem to_param (g : Graph G) : ∃ f : Surface G →ₐ[K] Param G,
    f.comp (project G) = push G ∧ f (coordinate G) = value G := by
  obtain ⟨r,d,b⟩ := line_graph g
  obtain ⟨f,p⟩ := descend r (further_unit G) d
  have z (q : H 2 K) : f (project G q) = push G q := DFunLike.congr_fun p q
  refine ⟨f,p,d.mul_left_cancel ?_⟩
  rw [b,← z,← z,← map_mul,read]

theorem surface_graph [IsReduced (PlaneRing G)] (g : Graph G) :
    Right G (project G) (Polynomial.aeval (coordinate G)) := by
  apply (criterion g (t_unit G)).mp
  rw [Polynomial.aeval_X]
  exact ⟨relation G,d_unit G,read G⟩

theorem to_surface [IsReduced (PlaneRing G)] (g : Graph G) :
    ∃ f : Param G →ₐ[K] Surface G, f.comp (push G) = project G ∧ f (value G) = coordinate G := by
  obtain ⟨a,b⟩ := surface_graph g
  obtain ⟨f,c,d⟩ := param_descend a (t_unit G) (fun i => (b i).symm)
  exact ⟨f,d,(DFunLike.congr_fun c Polynomial.X).trans (Polynomial.aeval_X _)⟩
end
end EPI.Incidence.Coble.ParameterOpen
