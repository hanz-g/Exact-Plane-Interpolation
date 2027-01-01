import BiranIIOriginalFiniteSecondMarkedSmoothGeometry
import BiranIIOriginalFiniteSecondMarkedProjectivity
import BiranIIOriginalFiniteSecondMarkedFactorialDimension
import BiranIIOriginalPlaneNonnegativeEulerInputs
import BiranIINativeCofinalLineOfficialInvertible
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.Topology.KrullDimension.Basic

/-! Nonnegativity of the actual pulled hyperplane against every actual
prime curve of the original twice marked plane. For the given
codimension-one point, global generation of the genuine O(1)
gives a section nonvanishing at its image. Its actual pullback has
an effective Cartier zero ideal missing the prime's generic point.
Proper intersection with that prime is nonnegative. This only uses
official global generation, not any sextic geometry or chart-ideal
reconstruction. -/
namespace BiranII.OriginalFiniteTwoStageHyperplanePrimeNonnegative
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData Scheme.Modules
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.JointOrdinary
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι] {ρ : Type z} [Fintype ρ]
attribute [local instance] MvPolynomial.gradedAlgebra


open TauCeti.AlgebraicGeometry
open BiranII.OriginalFiniteSecondMarkedSmoothGeometry


open BiranII.OriginalFiniteSecondMarkedProjectivity
open BiranII.OriginalFiniteSecondMarkedFactorialDimension
open BiranII.OriginalPlaneNonnegativeEulerInputs BiranII.NativeCofinalLineOfficialInvertible
open EPI.ActualOpenDualFrame
open TauCeti.AlgebraicGeometry.LineBundleClass TauCeti.AlgebraicGeometry.Chow
open Order

theorem actual_original_finite_two_stage_hyperplane_prime_nonnegative
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let P := originalPlane k
    let X₁ := (originalFiniteProjectiveCenter p).blowup
    let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
    let I₂ : X₁.IdealSheafData := ⨅ r, (q r).ker
    let X₂ := I₂.blowup
    let β₂ := I₂.blowupToBase
    let g := β₂ ≫ β₁
    let _ : X₂.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ originalGlobalFirstGround p⟩
    let Q := Proj.twistingSheaf (grade k) 1
    let H := mk (⟨Q,actual_native_cofinal_line_isInvertible Q
      (actual_original_plane_nonnegative_cofinal k 1)⟩ : InvertibleSheaf P)
    ∃ (hInt : IsIntegral X₂) (hNoeth : IsNoetherian X₂)
      (hFact : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x)),
      let _ : IsIntegral X₂ := hInt
      let _ : IsNoetherian X₂ := hNoeth
      let _ : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x) := hFact
      ∀ η : CodimensionOnePoint X₂,
        0 ≤ classIntersectionNumber k X₂ (primeDivisorClass η) (LineBundleClass.pullback g H) := by
  classical
  intro P X₁ β₁ I₂ X₂ β₂ g ov Q H
  let _ : X₂.Over (Spec (CommRingCat.of k)) := ov
  have hGeom := actual_original_finite_second_marked_smooth_geometry p hp q hq hDistinct
  have hInt : IsIntegral X₂ := hGeom.1
  let _ : IsIntegral X₂ := hInt
  let _ : IsProper (X₂ ↘ Spec (CommRingCat.of k)) := hGeom.2.1
  have hNoeth : IsNoetherian X₂ := isNoetherian_of_finiteType (X₂ ↘ Spec (CommRingCat.of k))
  let _ : IsNoetherian X₂ := hNoeth
  let _ : X₂.IsProjectiveOver k := actual_original_finite_second_marked_projectivity p q
  have hFD := actual_original_finite_second_marked_factorial_dimension p hp q hq hDistinct
  have hFact : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x) := hFD.1
  let _ : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x) := hFact
  have hdim : topologicalKrullDim X₂ ≤ 2 := hFD.2.le
  refine ⟨hInt,hNoeth,hFact,?_⟩
  intro _intX _noethX _factX η
  let G := grade k
  let xs₀ : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  have hCov₀ : (⨆ i, Proj.basicOpen G (xs₀ i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G xs₀ (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  let xs : ULift.{u} (Fin 3) → MvPolynomial (Fin 3) k := fun i => xs₀ i.down
  have hx (i : ULift.{u} (Fin 3)) : xs i ∈ G 1 :=
    MvPolynomial.X_mem_homogeneousSubmodule i.down
  have hCov : (⨆ i, Proj.basicOpen G (xs i)) = ⊤ :=
    top_unique (hCov₀.ge.trans (iSup_le (fun i => le_iSup
      (fun j : ULift.{u} (Fin 3) => Proj.basicOpen G (xs j)) (ULift.up i))))
  let L : InvertibleSheaf P := ⟨Q,actual_native_cofinal_line_isInvertible Q
    (actual_original_plane_nonnegative_cofinal k 1)⟩
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P L.obj := L.property
  have hGG : L.IsGloballyGenerated := Proj.isGloballyGenerated_twistingSheaf xs hx hCov 1
  obtain ⟨s,hs⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp hGG) (g (η : X₂))
  let L₂ : InvertibleSheaf X₂ := (InvertibleSheaf.pullback g).obj L
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X₂
    ((Scheme.Modules.pullback g).obj L.obj) := L₂.property
  let t : Γ(L₂.obj,⊤) := g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge s
  have htη : (η : X₂) ∈ L₂.obj.nonvanishingLocus t := by
    change (η : X₂) ∈ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
      (g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge s)
    rw [g.nonvanishingLocus_pullbackSectionsLE_top s]
    exact (g.mem_preimage (U := L.obj.nonvanishingLocus s) (x := (η : X₂))).mpr hs
  have ht : t ≠ 0 := by
    intro hz
    rw [hz,Scheme.Modules.nonvanishingLocus_zero] at htη
    exact htη
  let I : X₂.IdealSheafData := L₂.zeroIdealSheaf t
  have hη : (η : X₂) ∉ I.support :=
    (L₂.notMem_support_zeroIdealSheaf_iff t (η : X₂)).mpr htη
  have hI : I.IsEffectiveCartier := L₂.isEffectiveCartier_zeroIdealSheaf ht
  have hInv : mk hI.toInvertibleSheaf = (mk L₂)⁻¹ :=
    L₂.mk_toInvertibleSheaf_zeroIdealSheaf ht
  have hPull : (mk hI.toInvertibleSheaf)⁻¹ = LineBundleClass.pullback g H := by
    calc
      (mk hI.toInvertibleSheaf)⁻¹ = mk L₂ := by rw [hInv,inv_inv]
      _ = LineBundleClass.pullback g H := (LineBundleClass.pullback_mk g L).symm
  let K := vanishingIdeal (⟨closure {(η : X₂)},isClosed_closure⟩ : Closeds X₂)
  let C := K.subscheme
  let ιC := K.subschemeι
  have hCdim : topologicalKrullDim
      (vanishingIdeal (⟨closure {(η : X₂)},isClosed_closure⟩ : Closeds X₂)).subscheme ≤ 1 := by
    rw [← topologicalKrullDim_range_of_isPreimmersion (vanishingIdeal _).subschemeι,
      range_subschemeι,coe_support_vanishingIdeal]
    refine TauCeti.topologicalKrullDim_closure_singleton_le_of_not_isMax (d := 1) ?_ ?_
    · intro x
      exact WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim x).trans hdim)
    · exact Order.coheight_ne_zero.mp (by simp [η.property])
  let _ : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hCdim
  have _ := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k hCdim
  have hCI : (I.comap ιC).IsEffectiveCartier :=
    hI.comap_subschemeι_vanishingIdeal_closure_singleton hη
  rw [← hPull,classIntersectionNumber_primeDivisorClass_left k hdim]
  exact LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_nonneg k ιC hI hCI

end
end BiranII.OriginalFiniteTwoStageHyperplanePrimeNonnegative
