import EPIPaperISexticOriginalCobleActualGammaCanonicalAQuotientBridge
import EPIPaperISexticOriginalCobleDVRShiftedRadialPlaneSectionReadback

/-! Native comparison on the exact original Γ_A, through the same first
glued Rees plane projection. The physical selected-chart factor, when
present, has precisely that induced affine plane coordinate homomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.ActualPlaneChartZero.NativeScheme (parameterization)
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenBase TwoOpenRees TwoOpenRelativeCover TwoOpenRelativeGlue
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane separator)
open EPIOneMarkedRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev G := originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K
private abbrev H := G K ≫ originalCobleDVROldToFirst K v
private abbrev F := CommRingCat.ofHom (originalCobleAffineNormalizationFromPlane K)
private abbrev ρ := CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K)))
private abbrev π₀ := originalCobleGluedOldProjection K
private abbrev π := originalCobleDVRFirstProjection K v
private abbrev r := originalCobleDVRPlaneParameterization K

theorem originalCobleDVRActualGammaA_to_first_plane :
    H K v ≫ π K v = Spec.map (ρ K ≫ F K) ≫ r K := by
  obtain ⟨s,_,hn,hp⟩ := originalCobleOldCenter_has_literal_twenty_factor_index K
  let z := Spec.map (CommRingCat.ofHom (originalCobleConductorReesChartRingHom K s hn hp))
  let p := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
  let a := originalCobleOldReesAffineToLeft K s
  let b := originalCobleOldLeftEmbedding K
  let c := originalCobleDVRPlaneCut K
  let x := originalCobleDVROldToFirst K v
  have hz : z ≫ (a ≫ b) = G K := (originalCobleActualGammaCanonicalA_native_carte K s hn hp).w
  have hb : b ≫ π₀ K = p ≫ parameterization K :=
    (originalTwoOpen_left_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K)
      (originalCobleOldCenterIdeal K) rfl).w.symm
  have hS : G K ≫ π₀ K = Spec.map (F K) ≫ parameterization K := by
    calc
      _ = (z ≫ (a ≫ b)) ≫ π₀ K := congrArg (fun y => y ≫ π₀ K) hz.symm
      _ = (z ≫ a) ≫ (b ≫ π₀ K) := by simp only [Category.assoc]
      _ = (z ≫ a) ≫ (p ≫ parameterization K) := congrArg (fun y => (z ≫ a) ≫ y) hb
      _ = ((z ≫ a) ≫ p) ≫ parameterization K := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun y => y ≫ parameterization K)
        (originalCobleConductorReesChart_over_affine K s hn hp)
  have hR : parameterization K ≫ c = Spec.map (ρ K) ≫ r K :=
    originalCobleDVRPlaneCut_native_X₀_arrow K
  change (G K ≫ x) ≫ π K v = _
  calc
    _ = G K ≫ (x ≫ π K v) := Category.assoc _ _ _
    _ = G K ≫ (π₀ K ≫ c) := congrArg (fun y => G K ≫ y) (originalCobleDVROldToFirst_over_plane K v)
    _ = (G K ≫ π₀ K) ≫ c := (Category.assoc _ _ _).symm
    _ = (Spec.map (F K) ≫ parameterization K) ≫ c := congrArg (fun y => y ≫ c) hS
    _ = Spec.map (F K) ≫ (parameterization K ≫ c) := Category.assoc _ _ _
    _ = Spec.map (F K) ≫ (Spec.map (ρ K) ≫ r K) := congrArg (fun y => Spec.map (F K) ≫ y) hR
    _ = (Spec.map (F K) ≫ Spec.map (ρ K)) ≫ r K := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun y => y ≫ r K) (Spec.map_comp (ρ K) (F K)).symm

private abbrev t := originalCobleDVRShiftedRadialIndex K v
private abbrev s (i : Fin 10) := separator (originalCobleDVRMarkedArc K v) i
private abbrev d (i : Fin 10) (c : K) :=
  originalCobleDVRSelectedReesDenominator K v (t K v i c) (s K v i)
private abbrev hd (i : Fin 10) (c : K) :=
  originalCobleDVRSelectedReesDenominator_degree K v (t K v i c) (s K v i)
private abbrev j (i : Fin 10) (c : K) := recoveredCobleDVRNativeSelectedChart K v (d K v i c) (hd K v i c)
private abbrev β (i : Fin 10) (c : K) := CommRingCat.ofHom (originalCobleDVRReesAwayCoeff K v (d K v i c))

theorem originalCobleDVRActualGammaA_physical_shifted_chart_plane_read
    (i : Fin 10) (c : K) (V : (Spec (CommRingCat.of (SrcA K))).Opens)
    (ℓ : V.toScheme ⟶ _) (hℓ : ℓ ≫ j K v i c = V.ι ≫ H K v) :
    ℓ ≫ Spec.map (β K v i c) = V.ι ≫ Spec.map (ρ K ≫ F K) := by
  let _ : IsOpenImmersion (r K) := originalCobleDVRPlaneParameterization_isOpenImmersion K
  apply (cancel_mono (r K)).mp
  have hJ : j K v i c ≫ π K v = Spec.map (β K v i c) ≫ r K :=
    originalCobleDVRShiftedRadialNativeChart_true_plane K v i c
  calc
    _ = ℓ ≫ (Spec.map (β K v i c) ≫ r K) := Category.assoc _ _ _
    _ = ℓ ≫ (j K v i c ≫ π K v) := congrArg (fun y => ℓ ≫ y) hJ.symm
    _ = (ℓ ≫ j K v i c) ≫ π K v := (Category.assoc _ _ _).symm
    _ = (V.ι ≫ H K v) ≫ π K v := congrArg (fun y => y ≫ π K v) hℓ
    _ = V.ι ≫ (H K v ≫ π K v) := Category.assoc _ _ _
    _ = V.ι ≫ (Spec.map (ρ K ≫ F K) ≫ r K) :=
      congrArg (fun y => V.ι ≫ y) (originalCobleDVRActualGammaA_to_first_plane K v)
    _ = _ := (Category.assoc _ _ _).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
