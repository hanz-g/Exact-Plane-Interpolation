import EPIPaperITwoTransport

/-! Straighten a closed projective-line stalk, respecting the specified quotient map to K. -/
namespace EPI.Incidence.Coble.TwoBranches
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
open MvPolynomial
variable {R : Type u} [CommRing R]

variable [IsAlgClosed K]

theorem normalize {M : Ideal (Aff K)} [M.IsPrime] (m : M.IsMaximal)
    (p : Localization.AtPrime M →+* K) (s : Function.Surjective p) :
    ∃ e : Localization.AtPrime M ≃+* Disk K, ∀ z, residue0 K (e z) = p z := by
  obtain ⟨a,h⟩ := at_value m
  let q := (residue0 K).comp (transport a h (RingEquiv.refl K)).toRingHom
  have sq : Function.Surjective q :=
    (residue0_surjective K).comp (transport a h (RingEquiv.refl K)).surjective
  obtain ⟨σ,t⟩ := compare_residues q p sq s
  have e : (residue0 K).comp (transport a h σ).toRingHom = p := by
    apply IsLocalization.ringHom_ext M.primeCompl
    apply RingHom.ext
    intro x
    change residue0 K (transport a h σ (algebraMap _ _ x)) = p (algebraMap _ _ x)
    rw [transport_residue,← t]
    exact congrArg σ (transport_residue a h (RingEquiv.refl K) x).symm
  exact ⟨transport a h σ,DFunLike.congr_fun e⟩

theorem normalize_line (y : Line K) (h : IsClosed {y})
    (p : (Line K).presheaf.stalk y →+* K) (s : Function.Surjective p) :
    ∃ e : (Line K).presheaf.stalk y ≃+* Disk K, ∀ z, residue0 K (e z) = p z := by
  obtain ⟨x,hx,⟨g⟩⟩ := affine_chart y
  obtain ⟨e,he⟩ := normalize (hx h) (p.comp g.symm.toRingHom) (s.comp g.symm.surjective)
  refine ⟨g.trans e, fun z => (he (g z)).trans ?_⟩
  exact congrArg p (g.symm_apply_apply z)

end
end EPI.Incidence.Coble.TwoBranches
