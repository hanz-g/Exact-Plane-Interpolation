import EPI.SeamParameterLine

/-! Lifting a parameter and its two coordinates satisfying the denominator equations. -/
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

theorem param_descend (h : IsUnit (σ G.den)) (p : IsUnit (ρ G.t))
    (d : ∀ i, σ G.den * ρ (X i) = σ (G.num i)) :
    ∃ f : Param G →ₐ[K] A, f.comp (line G) = σ ∧ f.comp (push G) = ρ := by
  obtain ⟨g,t⟩ := localized σ _ h
  have z (P : Polynomial K) : g (first G P) = σ P := DFunLike.congr_fun t P
  have l : g.comp (place G) = ρ := by
    apply MvPolynomial.algHom_ext
    intro i
    apply h.mul_left_cancel
    rw [d,AlgHom.comp_apply,← z,← z,← map_mul,place,aeval_X,← mul_assoc]
    have m : first G G.den * IsLocalization.Away.invSelf G.den = 1 :=
      IsLocalization.Away.mul_invSelf G.den
    rw [m,one_mul]
  have k : IsUnit (g (further G)) := by
    change IsUnit ((g.comp (place G)) G.t)
    rw [l]
    exact p
  obtain ⟨f,b⟩ := localized g _ k
  change f.comp (second G) = g at b
  exact ⟨f,by rw [line,← AlgHom.comp_assoc,b];exact t,by rw [push,← AlgHom.comp_assoc,b,l]⟩
end
end EPI.Incidence.Coble.ParameterOpen
