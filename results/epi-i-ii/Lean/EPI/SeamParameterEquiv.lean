import EPI.SeamParameterMaps

/-! The two maps are inverse on the rings, uniquely and with specified readback. -/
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

structure Identification (G : Piece K) where
  iso : Surface G ≃ₐ[K] Param G
  plane : ∀ p, iso (project G p) = push G p
  parameter : iso (coordinate G) = value G

theorem identify [IsAlgClosed K] [IsReduced (PlaneRing G)] (g : Graph G) :
    Nonempty (Identification G) := by
  obtain ⟨f,p,q⟩ := to_param g
  obtain ⟨k,l,m⟩ := to_surface g
  have h : f.comp k = AlgHom.id K (Param G) := by
    apply param_ext G
    rw [AlgHom.comp_apply,m,q,AlgHom.id_apply]
  have b : k.comp f = AlgHom.id K (Surface G) := by
    apply surface_ext
    rw [AlgHom.comp_assoc,p,l,AlgHom.id_comp]
  exact ⟨AlgEquiv.ofAlgHom f k h b,fun a => DFunLike.congr_fun p a,q⟩

theorem Identification.unique (u v : Identification G) : u.iso = v.iso := by
  have h : u.iso.toAlgHom = v.iso.toAlgHom := by
    apply surface_ext
    exact AlgHom.ext fun p => (u.plane p).trans (v.plane p).symm
  exact AlgEquiv.ext fun a => DFunLike.congr_fun h a

theorem Identification.readback (u : Identification G) :
    u.iso.symm (value G) = coordinate G ∧ ∀ p, u.iso.symm (push G p) = project G p :=
  ⟨by rw [← u.parameter,AlgEquiv.symm_apply_apply],
    fun p => by rw [← u.plane,AlgEquiv.symm_apply_apply]⟩
end
end EPI.Incidence.Coble.ParameterOpen
