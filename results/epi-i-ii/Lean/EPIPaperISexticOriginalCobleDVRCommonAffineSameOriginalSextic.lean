import EPIPaperISexticOriginalCobleDVRFirstWholeLeftNativePolynomial
import EPIPaperISexticOriginalCobleDVRShiftedRadialPlaneSectionReadback

/-! The same original F and the same τ both restrict as the
identical actual sections on the common first-family affine. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII EPIOneMarkedRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center separator Plane)
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
attribute [local instance] originalCobleDVRSelectedFirstLeft_openImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev W := originalCobleDVRFirstWholeLeftOpen K v
private abbrev O (t : actualReesIndex (J K v)) := originalCobleDVRSelectedGluedAffineOpen K v t 1
private abbrev U (i : Fin 10) (c : K) := originalCobleDVRShiftedRadialOpen K v i c
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t 1
private abbrev E (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedSectionsEquiv K v t 1 (O K v t) rfl
private abbrev lift (p : Poly₂ K) :=
  (MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)) p
private abbrev F := literalOriginalY0Equation K
private abbrev r {U V : (Y K v).Opens} (h : U ≤ V) : Γ(Y K v,V) ⟶ Γ(Y K v,U) :=
  (Y K v).presheaf.map (homOfLE h).op

abbrev originalCobleDVRCanonicalSelectedSextic (t : actualReesIndex (J K v)) :
    Γ(Y K v,(O K v t).val) :=
  (E K v t).symm (originalCobleDVRReesAwayCoeff K v (d K v t) (lift K (F K)))

private theorem r_comp_r {U V W : (Y K v).Opens} (h : U ≤ V) (k : V ≤ W) :
    r K v k ≫ r K v h = r K v (h.trans k) :=
  ((Y K v).presheaf.map_comp (homOfLE k).op (homOfLE h).op).symm

theorem originalCobleDVRFirstAffineTau_restrict
    (U V : (Y K v).affineOpens) (h : V.val ≤ U.val) :
    r K v h (originalCobleDVRSecondAffineTau K v U) =
      originalCobleDVRSecondAffineTau K v V := by
  let π := originalCobleDVRFirstCoefficientProjection K v
  let a := (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv (PowerSeries.X : PowerSeries K)
  have hπ : π.appLE ⊤ U.val le_top ≫ r K v h = π.appLE ⊤ V.val le_top :=
    π.appLE_map le_top (homOfLE h).op
  exact ConcreteCategory.congr_hom hπ a

private theorem whole_left_read_with_native_equivalence
    (d : reesAlgebra (J K v)) (hd : d ∈ reesAlgebra.grade (J K v) 1) (U : (Y K v).affineOpens)
    (hU : U.val = originalCobleDVRFirstLeft K v ''ᵁ Proj.basicOpen (reesAlgebra.grade (J K v)) d)
    (hW : U.val ≤ W K v) (p : Plane K) :
    recoveredCobleDVRNativeSelectedSectionsEquiv K v d hd U hU
      (r K v hW (originalCobleDVRFirstWholeLeftNativePolynomial K v p)) =
      originalCobleDVRReesAwayCoeff K v d p := by
  exact (recoveredCobleDVRNativeSelectedSections_apply K v d hd U hU
    (r K v hW (originalCobleDVRFirstWholeLeftNativePolynomial K v p))).trans
      (originalCobleDVRFirstWholeLeftNativePolynomial_read_native K v d hd U hU hW p)

theorem originalCobleDVRCommonAffine_same_original_sextic
    (t : actualReesIndex (J K v)) (i : Fin 10) (c : K)
    (V : (Y K v).affineOpens) (h₀ : V.val ≤ (O K v t).val) (h₁ : V.val ≤ (U K v i c).val) :
    r K v h₀ (originalCobleDVRCanonicalSelectedSextic K v t) =
      r K v h₁ (originalCobleDVRShiftedRadialSectionEval K v i c (F K)) := by
  let z := originalCobleDVRFirstWholeLeftNativePolynomial K v (lift K (F K))
  let p := separator (originalCobleDVRMarkedArc K v) i
  let t₁ := originalCobleDVRShiftedRadialIndex K v i c
  let E₀ := E K v t
  let E₁ := originalCobleDVRSelectedSectionsEquiv K v t₁ p (U K v i c) rfl
  let B₀ := originalCobleDVRReesAwayCoeff K v (d K v t) (lift K (F K))
  have k₀ : (O K v t).val ≤ W K v := (originalCobleDVRFirstLeft K v).image_mono le_top
  have k₁ : (U K v i c).val ≤ W K v := (originalCobleDVRFirstLeft K v).image_mono le_top
  have hk₀ := whole_left_read_with_native_equivalence K v
    (originalCobleDVRSelectedReesDenominator K v t 1)
    (originalCobleDVRSelectedReesDenominator_degree K v t 1) (O K v t) rfl k₀ (lift K (F K))
  have hk₁ := whole_left_read_with_native_equivalence K v
    (originalCobleDVRSelectedReesDenominator K v t₁ p)
    (originalCobleDVRSelectedReesDenominator_degree K v t₁ p) (U K v i c) rfl k₁ (lift K (F K))
  have hF₀ : r K v k₀ z = originalCobleDVRCanonicalSelectedSextic K v t :=
    E₀.injective (hk₀.trans (E₀.apply_symm_apply B₀).symm)
  have hF₁ : r K v k₁ z = originalCobleDVRShiftedRadialSectionEval K v i c (F K) :=
    E₁.injective (hk₁.trans (originalCobleDVRShiftedRadialSectionEval_is_native_pullback K v i c (F K)).symm)
  have hcomp : r K v k₀ ≫ r K v h₀ = r K v k₁ ≫ r K v h₁ :=
    (r_comp_r K v h₀ k₀).trans (r_comp_r K v h₁ k₁).symm
  exact (congrArg (r K v h₀) hF₀.symm).trans
    ((ConcreteCategory.congr_hom hcomp z).trans (congrArg (r K v h₁) hF₁))

end EPIPaperISexticProj.E0AlgebraicSpecialization
