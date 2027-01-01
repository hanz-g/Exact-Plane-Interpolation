import EPI.SeamParameterSurface

/-! Universal property and generators of the surface piece. -/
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

theorem localized (f : A →ₐ[K] B) (t : A) (h : IsUnit (f t)) :
    ∃ g : Localization.Away t →ₐ[K] B,
      g.comp (IsScalarTower.toAlgHom K A (Localization.Away t)) = f := by
  refine ⟨IsLocalization.Away.liftAlgHom t h,?_⟩
  apply AlgHom.ext
  intro x
  exact IsLocalization.Away.lift_eq (S:=Localization.Away t) t (g:=f.toRingHom) h x

theorem descend (h : ρ G.eqn = 0) (t : IsUnit (ρ G.t)) (d : IsUnit (ρ G.d)) :
    ∃ f : Surface G →ₐ[K] A, f.comp (project G) = ρ := by
  let q : PlaneRing G →ₐ[K] A := Ideal.Quotient.liftₐ _ ρ (by
    intro P g
    obtain ⟨Q,rfl⟩ := Ideal.mem_span_singleton.mp g
    rw [map_mul,h,zero_mul])
  have u : IsUnit (q (cut G)) := by
    change IsUnit (ρ (G.t * G.d))
    rw [map_mul]
    exact t.mul d
  obtain ⟨f,g⟩ := localized q _ u
  refine ⟨f,?_⟩
  rw [project,← AlgHom.comp_assoc,g]
  rfl

theorem surface_ext {f g : Surface G →ₐ[K] A} (h : f.comp (project G) = g.comp (project G)) :
    f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (cut G))
  apply Ideal.Quotient.algHom_ext K
  exact h

theorem surface_coordinates {f g : Surface G →ₐ[K] A}
    (h : ∀ i, f (project G (X i)) = g (project G (X i))) : f = g :=
  surface_ext (MvPolynomial.algHom_ext h)
end
end EPI.Incidence.Coble.ParameterOpen
