import EPIPaperICommonGermUniformProposition

/-! The degree-zero top map is an isomorphism for every quotient map. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
  {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
attribute [local instance] openAlgebra

open Hartogs


theorem project_base [V.IsQuasicoherent] [W.IsQuasicoherent] (π : V ⟶ W) (T : X.Modules) : IsIso (project π 0 T) := by
  let f := SheafOfModules.symmetricPowerZeroIso X.sheaf
  let e : symPow V 0 ≅ symPow W 0 := power_zero V ≪≫ (power_zero W).symm
  have w : nativeSymMap π 0 = e.hom := by
    apply (cancel_mono (power_zero W).hom).mp
    rw [show e.hom = (power_zero V).hom ≫ (power_zero W).inv from rfl,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact (f.hom.naturality π).trans (Category.comp_id _)
  rw [project,w]
  exact (e ▷ᵢ T).isIso_hom

theorem root_sections [V.IsQuasicoherent] (j : 𝟙_ X.Modules ⟶ V) (π : V ⟶ M.obj)
    (K : Type u) [Field K] [X.Over (Spec (.of K))] (I : X.IdealSheafData)
    (u₀ : ℕ → ℕ) (T : X.Modules) :
    Function.Injective (highest K j π I u₀ 0 T) := by
  have := project_base π T
  intro x y h
  exact Subtype.ext (Lift.mono_section (project π 0 T) ⊤ h)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
