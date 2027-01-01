import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitPlaneMap
import EPIPaperISexticOriginalCobleDVRPlaneSexticActualX0Dehom
import EPIPaperISexticOriginalCobleDVRFirstAffineFixedSexticOldReduction
import EPIPaperISexticOriginalCobleDVRSecondCenterFixedSexticPair

/-! The same native F used in the canonical conductor residual equation
is exactly the pullback of the fixed relative sextic on the same actual
unit-cut affine. No replacement by a scalar multiple is allowed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPIOneMarkedRees HomogeneousLocalization BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t 1
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev U (t : actualReesIndex (J K v)) (f : B K v t) :=
  originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
private abbrev e (t : actualReesIndex (J K v)) (f : B K v t) :=
  originalCobleDVRCanonicalNativeGammaUnitPlaneCoeff K v t f
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev X₀ := originalCobleDVRPlane_X₀ K
private abbrev D₀ := Proj.basicOpen (G K) (X₀ K)
private abbrev π := originalCobleDVRFirstProjection K v
private abbrev a := Proj.awayι (G K) (X₀ K) (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one

omit [CharZero K] [IsAlgClosed K] in
private theorem canonical_X0_fromSpec
    (hD : IsAffineOpen (D₀ K)) :
    hD.fromSpec = Spec.map (Proj.awayToSection (G K) (X₀ K)) ≫ a K := by
  let _ : IsIso (D₀ K).toSpecΓ := by rw [← hD.isoSpec_hom]; infer_instance
  rw [← cancel_epi (D₀ K).toSpecΓ, hD.toSpecΓ_fromSpec]
  change (D₀ K).ι = (D₀ K).toSpecΓ ≫ Spec.map (Proj.awayToSection (G K) (X₀ K)) ≫
    Proj.awayι (G K) (X₀ K) (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one
  rw [← Proj.basicOpenIsoSpec_inv_ι (G K) (X₀ K) (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one,
    ← Category.assoc, ← Category.assoc, ← Proj.basicOpenToSpec,
    ← Proj.basicOpenIsoSpec_hom (G K) (X₀ K) (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one,
    Iso.hom_inv_id, Category.id_comp]

theorem originalCobleDVRCanonicalNativeGammaUnitOpen_X0_section_read
    (t : actualReesIndex (J K v)) (f : B K v t)
    (hU : (U K v t f).val≤(π K v) ⁻¹ᵁ D₀ K) :
    Proj.awayToSection (G K) (X₀ K) ≫ (π K v).appLE (D₀ K) (U K v t f).val hU =
      CommRingCat.ofHom ((e K v t f).comp (originalCobleDVRPlaneDehom K)) := by
  let U₀ := U K v t f
  let hD : IsAffineOpen (D₀ K) :=
    Proj.isAffineOpen_basicOpen (G K) (X₀ K) (originalCobleDVRPlane_X₀_degree K) Nat.zero_lt_one
  let l := Proj.awayToSection (G K) (X₀ K)
  let k := (π K v).appLE (D₀ K) U₀.val hU
  let r := CommRingCat.ofHom (originalCobleDVRPlaneDehom K)
  let E := CommRingCat.ofHom (e K v t f)
  have hπ := IsAffineOpen.SpecMap_appLE_fromSpec (π K v) hD U₀.property hU
  have h₀ : Spec.map (l ≫ k) ≫ a K = U₀.property.fromSpec ≫ π K v :=
    (congrArg (fun z => z ≫ a K) (Spec.map_comp l k)).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun z => Spec.map k ≫ z)
        (canonical_X0_fromSpec K hD).symm).trans hπ))
  have hParam : originalCobleDVRPlaneParameterization K=Spec.map r ≫ a K := rfl
  have h₁ : U₀.property.fromSpec ≫ π K v = Spec.map (r ≫ E) ≫ a K :=
    (originalCobleDVRCanonicalNativeGammaUnitOpen_over_plane K v t f).trans
      ((congrArg (fun z => Spec.map E ≫ z) hParam).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ a K) (Spec.map_comp r E).symm)))
  have hh : l ≫ k = r ≫ E := Spec.map_injective ((cancel_mono (a K)).mp (h₀.trans h₁))
  exact hh

theorem originalCobleDVRCanonicalNativeGammaUnitOpen_fixed_sextic_actual_read
    (t : actualReesIndex (J K v)) (f : B K v t) (hU : (U K v t f).val≤(π K v) ⁻¹ᵁ D₀ K) :
    originalCobleDVRFirstFixedSexticOnAffine K v 0 (U K v t f) (D₀ K) le_rfl hU =
    e K v t f ((MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K))
      (literalOriginalY0Equation K)) := by
  let a₀ := originalCobleDVRPlaneFixedSexticFraction K 0
  let s := Proj.awayToSection (G K) (X₀ K) a₀
  have hId : (originalCobleDVRPlane K).presheaf.map (homOfLE (le_rfl : D₀ K≤D₀ K)).op s=s := by
    have h : (homOfLE (le_rfl : D₀ K≤D₀ K)).op = 𝟙 (op (D₀ K)) := Subsingleton.elim _ _
    exact (ConcreteCategory.congr_hom (congrArg (originalCobleDVRPlane K).presheaf.map h) s).trans
      (ConcreteCategory.congr_hom ((originalCobleDVRPlane K).presheaf.map_id (op (D₀ K))) s)
  have hRead := ConcreteCategory.congr_hom
    (originalCobleDVRCanonicalNativeGammaUnitOpen_X0_section_read K v t f hU) a₀
  change (π K v).appLE (D₀ K) (U K v t f).val hU
    ((originalCobleDVRPlane K).presheaf.map (homOfLE (le_rfl : D₀ K≤D₀ K)).op s) = _
  exact (congrArg ((π K v).appLE (D₀ K) (U K v t f).val hU) hId).trans
    (hRead.trans (congrArg (e K v t f) (originalCobleDVRPlaneFixedSextic_X₀_dehom_original_equation K)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
