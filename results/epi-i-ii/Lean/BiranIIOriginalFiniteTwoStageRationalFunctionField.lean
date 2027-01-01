import BiranIIOriginalFiniteSecondMarkedSmoothGeometry
import EPIPaperIOriginalX0MarkedPointNativeReadback
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-! The literal original twice marked plane has rational function
field k(x,y), compatibly with the actual two blowdown maps and the
original affine X₀ chart. No arbitrary birational presentation or
new marking is chosen. This makes it possible to use a primitive
polynomial basis of any signed moving Cartier line. -/
namespace BiranII.OriginalFiniteTwoStageRationalFunctionField
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPIPaperI.OriginalX0MarkedPointNativeReadback
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.OriginalFiniteSecondMarkedSmoothGeometry
open BiranII.NativeStandardProjectivePlaneIntegral
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k] [CharZero k] {ι : Type v} [Fintype ι]
  {ρ : Type w} [Fintype ρ]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem support_ne_top_of_off_nonempty {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (h : (I.support.compl : Set Y).Nonempty) : I.support ≠ ⊤ := by
  intro ht
  obtain ⟨x,hx⟩ := h
  change x ∉ I.support at hx
  exact hx ((congrArg (fun Z : TopologicalSpace.Closeds Y => x ∈ Z) ht).mpr
    (show x ∈ (⊤ : TopologicalSpace.Closeds Y) from Set.mem_univ x))

theorem actual_original_twice_marked_rational_function_field
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 _)
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let P := originalPlane k
    let Y := (originalFiniteProjectiveCenter p).blowup
    let J : Y.IdealSheafData := ⨅ b, (q b).ker
    let X := J.blowup
    let g := J.blowupToBase ≫ (originalFiniteProjectiveCenter p).blowupToBase
    let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (grade k)⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨J.blowupToBase ≫ originalGlobalFirstGround p⟩
    let _ : IsOpenImmersion (parameterization k) := originalX₀CoverParameterization_openImmersion
    ∃ (hP : IsIntegral P) (hX : IsIntegral X),
      let _ : IsIntegral P := hP
      let _ : IsIntegral X := hX
      ∃ hDom : IsDominant g,
        let _ : IsDominant g := hDom
        ∃ e : X.functionField ≃ₐ[k] FractionRing (Poly₂ k),
          ∀ a : P.functionField,
            e (g.functionFieldMap a) =
              (parameterization k).functionFieldAlgEquivOfIsOpenImmersion
                originalParameterization_overCoefficients (FractionRing (Poly₂ k)) a := by
  intro P Y J X g overP overX hOpen
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : IsOpenImmersion (parameterization k) := hOpen
  let I := originalFiniteProjectiveCenter p
  let β := I.blowupToBase
  let γ := J.blowupToBase
  let π := Proj.toSpecCoeff (grade k)
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨originalGlobalFirstGround p⟩
  let hP : IsIntegral P := actual_native_coordinate_projective_space_integral (0 : Fin 3)
  let _ : IsIntegral P := hP
  let geomY := actual_original_finite_first_geometry p hp
  let _ : IsIntegral Y := geomY.1
  let hX : IsIntegral X := (actual_original_finite_second_marked_smooth_geometry p hp q hq hDistinct).1
  let _ : IsIntegral X := hX
  let _ : IsProper π := EPIPaperI.CriticalOriginalProjectivePlaneProper.original_projective_plane_to_coefficient_isProper k
  let _ : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : IsProper (originalGlobalFirstGround p) := geomY.2.1
  let _ : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian (originalGlobalFirstGround p)
  let _ : IsModification β := I.isModification_blowupToBase_of_irreducibleSpace
    (support_ne_top_of_off_nonempty I (actual_original_finite_first_off_nonempty p hp))
  let _ : IsModification γ := J.isModification_blowupToBase_of_irreducibleSpace
    (support_ne_top_of_off_nonempty J (actual_original_finite_second_off_nonempty p hp q hq hDistinct))
  let hDom : IsDominant g := inferInstanceAs (IsDominant (γ ≫ β))
  let _ : IsDominant g := hDom
  let _ : IsIso g.functionFieldMap := inferInstanceAs (IsIso (γ ≫ β).functionFieldMap)
  let _ : g.IsOver (Spec (CommRingCat.of k)) := ⟨Category.assoc γ β π⟩
  let f : P.functionField ≃ₐ[k] X.functionField :=
    AlgEquiv.ofBijective (g.functionFieldAlgHom k)
      (ConcreteCategory.bijective_of_isIso g.functionFieldMap)
  let eP := (parameterization k).functionFieldAlgEquivOfIsOpenImmersion
    originalParameterization_overCoefficients (FractionRing (Poly₂ k))
  refine ⟨hP,hX,hDom,f.symm.trans eP,?_⟩
  intro a
  exact congrArg eP (f.symm_apply_apply a)

end
end BiranII.OriginalFiniteTwoStageRationalFunctionField
