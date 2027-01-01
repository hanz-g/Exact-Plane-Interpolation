import BiranIISchemeModuleAffineCover
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! A regular generator identifies the image and detects the kernel on an affine open. -/
namespace EPI.Shared
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem iso_app_of_regular_principal_frame
    {X : Scheme.{u}} {M : X.Modules} (I : X.IdealSheafData) (V : X.affineOpens)
    (φ : M ⟶ I.sheaf) (e : Γ(X, V.val) ≃ₗ[Γ(X, V.val)] Γ(M, V.val))
    (a : Γ(X, V.val)) (hI : I.ideal V = Ideal.span ({a} : Set Γ(X, V.val)))
    (ha : IsSMulRegular Γ(X, V.val) a)
    (he : ∀ q, I.sheafι.app V.val (φ.app V.val (e q)) = q * a) :
    IsIso (φ.app V.val) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_, ?_⟩
  · intro s t hst
    obtain ⟨r, rfl⟩ := e.surjective s
    obtain ⟨q, rfl⟩ := e.surjective t
    apply congrArg e
    apply ha
    change a * r = a * q
    exact (mul_comm a r).trans ((he r).symm.trans
      ((congrArg (I.sheafι.app V.val) hst).trans ((he q).trans (mul_comm q a))))
  · intro z
    let w : Γ(X, V.val) := I.sheafι.app V.val z
    have hz : w ∈ I.sections V.val := I.sheafι_app_mem V.val z
    rw [I.sections_eq_ideal V, hI] at hz
    obtain ⟨r, hr⟩ := (Ideal.mem_span_singleton' (x := w) (y := a)).mp hz
    exact ⟨e r, I.sheafι_app_injective V.val ((he r).trans hr)⟩

end EPI.Shared
