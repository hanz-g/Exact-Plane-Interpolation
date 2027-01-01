import EPI.SeamMixedComparison

/-! Every closed point of a parameter open evaluates at the polynomial forward coordinates. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.PlaneBlowup
variable {r : Patch} {s : PatchIndex} {z w₀ v₀ : Fin 2 → K} {j₀ : Ten}
open EPI.Incidence.Coble.ParameterOpen
variable {U W : ParameterOpen.Window e F} {G₀ : Piece K}

theorem closed_eval (ψ : A →ₐ[K] K) (ρ : H 2 K →ₐ[K] A) :
    ∃ z, (ψ.comp ρ).toRingHom = eval z := by
  let z := fun i => ψ (ρ (X i))
  have k : ψ.comp ρ = aeval z :=
    MvPolynomial.algHom_ext fun i => (aeval_X z i).symm
  exact ⟨z,by rw [k];ext <;> simp⟩

theorem closed_line (G : Piece K) (ψ : Param G →ₐ[K] K) (p : Polynomial K) :
    ψ (ParameterOpen.line G p) = p.eval (ψ (ParameterOpen.value G)) := by
  have h : ψ.comp (ParameterOpen.line G) = Polynomial.aeval (ψ (ParameterOpen.value G)) :=
    Polynomial.algHom_ext (Polynomial.aeval_X _).symm
  exact DFunLike.congr_fun h p

theorem graph_point (G : Piece K) (ψ : Param G →ₐ[K] K)
    (r : (ψ.comp (ParameterOpen.push G)).toRingHom = eval z) :
    eval z G.t ≠ 0 ∧ G.den.eval (ψ (ParameterOpen.value G)) ≠ 0 ∧
      ∀ k, (G.num k).eval (ψ (ParameterOpen.value G)) = G.den.eval (ψ (ParameterOpen.value G))*z k := by
  have h := ((further_unit G).map ψ).ne_zero
  have t := ((den_unit G).map ψ).ne_zero
  rw [← closed_line]
  refine ⟨by rw [← r];exact h,t,fun k => ?_⟩
  rw [← closed_line,← fraction,map_mul]
  have x : ψ (ParameterOpen.push G (X k)) = z k :=
    (DFunLike.congr_fun r _).trans (eval_X k)
  rw [x]
end
end EPI.Incidence.Coble.MixedInverse
