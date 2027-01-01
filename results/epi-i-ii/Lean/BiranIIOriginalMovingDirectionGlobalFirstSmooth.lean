import BiranIIJointOrdinarySmoothMarks
import EPIPaperICriticalOriginalProjectivePlaneProper
import BiranIIOriginalMovingDirectionGlobalSelectedCover
import EPIPaperIOriginalLabelledPointDisjointness
import EPI.SeamProperSmooth
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Product

/-! The actual first global blowup at arbitrary finite distinct original
proper affine-labelled points is smooth of relative dimension two.
The selected pivots are smooth individually. Global smoothness follows from the
finite rational centre theorem, also applicable to subsequent blowups. -/
namespace BiranII.OriginalMovingDirectionGlobalFirstSmooth
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalLabelledPointDisjointness
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalSelectedCover
open EPI.Incidence.Coble.ProperBridge
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual localized native pivot has the same k-structure as
its polynomial coordinate ring. In particular it is smooth of
relative dimension two by the actual ring iso and localization. -/
theorem actual_native_selected_direction_ground_smooth
    (p : k × k) (i : Fin 2) (s : R k) :
    SmoothOfRelativeDimension 2 (Spec.map (CommRingCat.ofHom
      (((localizedDirectionCoefficient p i (nativeCoeff p i s)).comp (nativeCoeff p i)).comp
        (MvPolynomial.C : k →+* R k)))) := by
  let E : R k ≃+* NativeChart p i := EPI.Incidence.Coble.PlaneBlowup.polynomialChart p i
  let r : R k →+* NativeChart p i := E.toRingHom
  let η : CommRingCat.of (R k) ≅ CommRingCat.of (NativeChart p i) := E.toCommRingCatIso
  let c := localizedDirectionCoefficient p i (nativeCoeff p i s)
  let C : k →+* R k := MvPolynomial.C
  have hC (r : k) : nativeCoeff p i (C r) = E (C r) := by
    apply E.symm.injective
    exact (EPI.Incidence.Coble.PlaneBlowup.original_map p i (C r)).trans
      ((EPI.Incidence.Coble.PlaneBlowup.blow_C p i r).trans (E.symm_apply_apply (C r)).symm)
  have hMap : ((c.comp (nativeCoeff p i)).comp C) = c.comp (r.comp C) :=
    RingHom.ext (fun r => congrArg c (hC r))
  let l := Spec.map (CommRingCat.ofHom c)
  let a : Spec (CommRingCat.of (NativeChart p i)) ⟶ Spec (CommRingCat.of (R k)) :=
    Spec.map (CommRingCat.ofHom r)
  let b := Spec.map (CommRingCat.ofHom C)
  have hOver : Spec.map (CommRingCat.ofHom ((c.comp (nativeCoeff p i)).comp C)) = l ≫ a ≫ b := by
    let cr : CommRingCat.of k ⟶ CommRingCat.of (NativeChart p i) :=
      CommRingCat.ofHom (r.comp C)
    let cc : CommRingCat.of (NativeChart p i) ⟶
        CommRingCat.of (DirectionPrincipalChart p i (nativeCoeff p i s)) :=
      CommRingCat.ofHom c
    have hCR : Spec.map cr = a ≫ b :=
      (congrArg (fun q : CommRingCat.of k ⟶ CommRingCat.of (NativeChart p i) =>
        Spec.map q) (CommRingCat.ofHom_comp C r)).trans
          (Spec.map_comp (CommRingCat.ofHom C) (CommRingCat.ofHom r))
    calc
      _ = Spec.map (CommRingCat.ofHom (c.comp (r.comp C))) :=
        congrArg (fun q : k →+* DirectionPrincipalChart p i (nativeCoeff p i s) =>
          Spec.map (CommRingCat.ofHom q)) hMap
      _ = Spec.map (cr ≫ cc) :=
        congrArg (fun q : CommRingCat.of k ⟶
          CommRingCat.of (DirectionPrincipalChart p i (nativeCoeff p i s)) => Spec.map q)
          (CommRingCat.ofHom_comp (r.comp C) c)
      _ = l ≫ Spec.map cr := Spec.map_comp cr cc
      _ = l ≫ a ≫ b := congrArg (fun q => l ≫ q) hCR
  let _ : IsOpenImmersion l :=
    Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := CommRingCat.of (NativeChart p i)) (nativeCoeff p i s)
  let _ : IsIso a := by
    change IsIso ((Scheme.Spec.mapIso η.op).hom)
    infer_instance
  let _ : IsOpenImmersion a := IsOpenImmersion.of_isIso a
  let _ : SmoothOfRelativeDimension 0 l := inferInstance
  let _ : SmoothOfRelativeDimension 0 a := inferInstance
  let _ : SmoothOfRelativeDimension 2 b := smooth_chart k 2
  change SmoothOfRelativeDimension 2 (Spec.map (CommRingCat.ofHom ((c.comp (nativeCoeff p i)).comp C)))
  rw [hOver]
  exact inferInstanceAs (SmoothOfRelativeDimension (0+(0+2)) (l ≫ a ≫ b))

variable {ι : Type w} [Fintype ι]

theorem actual_original_global_selected_direction_pivot_smooth
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* Localization.Away (nativeCoeff (p j) i s))
    (hCoe : ∀ f : R k, e (coefficient (center p) a s f) =
      ((localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s)).comp (nativeCoeff (p j) i)) f) :
    SmoothOfRelativeDimension 2
      (originalGlobalSelectedDirectionPivot p j i s a e ≫ originalGlobalFirstGround p) := by
  rw [actual_original_global_selected_direction_pivot_over_ground p j i s a e hCoe]
  exact actual_native_selected_direction_ground_smooth (p j) i s

/-- The global map is the first application of the general surface theorem. -/
theorem actual_original_finite_projective_first_blowup_smooth
    (p : ι → k × k) (hd : Function.Injective p) :
    SmoothOfRelativeDimension 2 (originalGlobalFirstGround p) := by
  let π := Proj.toSpecCoeff (R := k) (EPIPaperI.ActualPlaneChartZero.grade k)
  let _ : IsProper π := EPIPaperI.CriticalOriginalProjectivePlaneProper.original_projective_plane_to_coefficient_isProper k
  let _ : IsSeparated π := inferInstance
  let _ : SmoothOfRelativeDimension 2 π := smooth_space k 2
  let m (j : ι) := originalPointX₀ (p j).1 (p j).2
  have hbase (j : ι) : m j ≫ π = 𝟙 (Spec (.of k)) :=
    EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover.originalPointX₀_over_coefficients
      (p j).1 (p j).2
  have inj : Function.Injective (fun j => m j (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hd (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  have a := BiranII.JointOrdinary.smooth_marks (Y:=originalPlane k) (k:=k) π m hbase inj
  unfold originalGlobalFirstGround originalFiniteProjectiveCenter
  exact a

end
end BiranII.OriginalMovingDirectionGlobalFirstSmooth
