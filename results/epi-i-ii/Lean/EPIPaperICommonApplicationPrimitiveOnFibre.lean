import EPIPaperICommonApplicationPrimitiveOverTrait
import EPIPaperISectionCurveTest

/-! A primitive section stays primitive on any presentation of the closed fibre. Only equality of the two kernels is used. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing

open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open BiranII.NativeFormalClosedFibreAffine BiranII.NativePrincipalClosedSectionsResidue
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
variable {K : Type u} [Field K] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of (PowerSeries K))) [IsProper π] [Flat π] (M : InvertibleSheaf Y)
local notation "c₀" => Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))

theorem primitive_on_fibre {X : Scheme.{u}} {i : X ⟶ Y} {v : X ⟶ Spec (.of K)}
    (a : IsPullback i v π c₀) {w : Γ(M.obj,⊤)} (hw : w ≠ 0) :
    ∃ z : Γ(M.obj,⊤), i.pullbackSections M.obj ⊤ z ≠ 0 := by
  have : IsClosedImmersion c₀ := IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  let I := (pullback.fst π c₀).ker
  have e : I = i.ker :=
    (ker_eq_comap_of_isPullback c₀ (IsPullback.of_hasPullback π c₀)).trans
      (ker_eq_comap_of_isPullback c₀ a).symm
  obtain ⟨z,hz⟩ := primitive_on_ideal π M hw
  refine ⟨z,fun h => hz ?_⟩
  change I.subschemeι.pullbackSections M.obj ⊤ z = 0
  rw [← SectionCurve.zero_test,← le_ker_iff_comap_eq_bot,ker_subschemeι,e,
    le_ker_iff_comap_eq_bot,SectionCurve.zero_test,h]

end
end EPI.Incidence.Coble.TwoWeights.Applications
