import EPI.SeamParameterPrincipal

/-! The principal open represents exactly the coefficients satisfying the forward equations. -/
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

theorem param_lift (h : IsUnit (σ (principal G))) :
    ∃! g : Param G →ₐ[K] A, g.comp (line G) = σ := by
  have := principal_local G
  let g : Param G →ₐ[K] A := IsLocalization.Away.liftAlgHom (principal G) h
  have t : g.comp (line G) = σ := by
    apply AlgHom.ext
    intro p
    rw [AlgHom.comp_apply,line_map]
    exact IsLocalization.Away.lift_eq (S:=Param G) _ (g:=σ.toRingHom) h p
  exact ⟨g,t,fun f u => param_ext G (DFunLike.congr_fun (u.trans t.symm) Polynomial.X)⟩

theorem principal_iff :
    IsUnit (σ (principal G)) ↔
      ∃ ρ : H 2 K →ₐ[K] A, IsUnit (ρ G.t) ∧ Right G ρ σ := by
  constructor
  · intro h
    obtain ⟨g,r,_⟩ := param_lift h
    rw [← r]
    refine ⟨g.comp (push G),(further_unit G).map g,(den_unit G).map g,fun i => ?_⟩
    rw [AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,← map_mul,fraction]
  rintro ⟨ρ,p,d,b⟩
  obtain ⟨f,k,_⟩ := param_descend d p (fun i => (b i).symm)
  rw [← k]
  exact (principal_unit G).map f

theorem rational_point (h : eval z G.t ≠ 0) (d : G.den.eval a ≠ 0)
    (v : ∀ i, (G.num i).eval a = G.den.eval a * z i) :
    (principal G).eval a ≠ 0 := by
  apply IsUnit.ne_zero
  change IsUnit (Polynomial.aeval a (principal G))
  refine principal_iff.mpr ⟨aeval z,?_,isUnit_iff_ne_zero.mpr d,fun i => ?_⟩
  · rw [aeval_eq_eval]
    exact isUnit_iff_ne_zero.mpr h
  rw [aeval_X]
  exact v i
end
end EPI.Incidence.Coble.ParameterOpen
