import EPIOneMarkedReesIdealSectionsGlue

/-! Actual base principal opens of the same affine marked Rees model.
No change of center or new polynomial coordinate chart is made. -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace EPIOneMarkedRees.IdealSections.Principal
open EPIOneMarkedRees.Overlap
noncomputable section
variable {K : Type*} [Field K]

def basePrincipal (d : R K) : (BaseScheme K).Opens :=
  PrimeSpectrum.basicOpen d

def principalPreimage (p : K × K) (d : R K) : (ReesScheme p).Opens :=
  (projection p) ⁻¹ᵁ basePrincipal d

def chartSlice (p : K × K) (i : Fin 2) (d : R K) : (ReesScheme p).Opens :=
  chartOpen p i ⊓ principalPreimage p d

def overlapSlice (p : K × K) (d : R K) : (ReesScheme p).Opens :=
  overlapOpen p ⊓ principalPreimage p d

theorem principalPreimage_eq_basicOpen (p : K × K) (d : R K) :
    principalPreimage p d = (ReesScheme p).basicOpen (topCoeff p d) := by
  change (projection p) ⁻¹ᵁ PrimeSpectrum.basicOpen d = _
  rw [← basicOpen_eq_of_affine (R := CommRingCat.of (R K)) d]
  exact Scheme.preimage_basicOpen_top (projection p) ((Scheme.ΓSpecIso (CommRingCat.of (R K))).inv d)

private theorem chart_projection_exact (p : K × K) (i : Fin 2) :
    chartInclusion p i ≫ projection p = Spec.map (CommRingCat.ofHom (nativeCoeff p i)) :=
  chartInclusion_comp_coeff p i

theorem chart_preimage_principal (p : K × K) (i : Fin 2) (d : R K) :
    (chartInclusion p i) ⁻¹ᵁ principalPreimage p d =
      PrimeSpectrum.basicOpen (nativeCoeff p i d) := by
  let C : Scheme := Spec (CommRingCat.of (NativeChart p i))
  let U₀ : C.Opens := (chartInclusion p i) ⁻¹ᵁ principalPreimage p d
  let U₁ : C.Opens := (chartInclusion p i ≫ projection p) ⁻¹ᵁ basePrincipal d
  let U₂ : C.Opens := Spec.map (CommRingCat.ofHom (nativeCoeff p i)) ⁻¹ᵁ basePrincipal d
  let U₃ : C.Opens := PrimeSpectrum.basicOpen (nativeCoeff p i d)
  have h₀ : U₀ = U₁ :=
    (Scheme.Hom.comp_preimage (chartInclusion p i) (projection p) (basePrincipal d)).symm
  have h₁ : U₁ = U₂ :=
    congrArg (fun f : C ⟶ BaseScheme K => f ⁻¹ᵁ basePrincipal d) (chart_projection_exact p i)
  have h₂ : U₂ = U₃ := SpecMap_preimage_basicOpen (CommRingCat.ofHom (nativeCoeff p i)) d
  change U₀ = U₃
  exact Eq.trans h₀ (Eq.trans h₁ h₂)

/-- The actual chart projection, restricted to the actual base principal open. -/
def nativeChartPrincipalArrow (p : K × K) (i : Fin 2) (d : R K) :
    Arrow.mk ((chartInclusion p i ≫ projection p) ∣_ (basePrincipal d)) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom (Localization.awayMap (nativeCoeff p i) d))) := by
  have h :
      Arrow.mk ((chartInclusion p i ≫ projection p) ∣_ (basePrincipal d)) =
        Arrow.mk ((Spec.map (CommRingCat.ofHom (nativeCoeff p i))) ∣_ (basePrincipal d)) :=
    congrArg (fun f : Spec (CommRingCat.of (NativeChart p i)) ⟶ BaseScheme K =>
      Arrow.mk (f ∣_ (basePrincipal d))) (chart_projection_exact p i)
  exact eqToIso h ≪≫ SpecMapRestrictBasicOpenIso (CommRingCat.ofHom (nativeCoeff p i)) d

def chartDenominator (p : K × K) (i : Fin 2) (d : R K) : Γ(ReesScheme p, chartOpen p i) :=
  chartSectionsHom p i (nativeCoeff p i d)

theorem chartSlice_eq_basicOpen (p : K × K) (i : Fin 2) (d : R K) :
    chartSlice p i d = (ReesScheme p).basicOpen (chartDenominator p i d) := by
  change chartOpen p i ⊓ principalPreimage p d = _
  rw [principalPreimage_eq_basicOpen,
    ← Scheme.basicOpen_res (ReesScheme p) (topCoeff p d)
      (homOfLE (show chartOpen p i ≤ ⊤ from le_top)).op]
  exact congrArg (ReesScheme p).basicOpen (chartTopCoeff p i d)

theorem chartSlice_isLocalization (p : K × K) (i : Fin 2) (d : R K) :
    IsLocalization.Away (chartDenominator p i d)
      Γ(ReesScheme p, (ReesScheme p).basicOpen (chartDenominator p i d)) :=
  (chartOpen_isAffine p i).isLocalization_basicOpen (chartDenominator p i d)

private theorem product_degree (p : K × K) :
    productDegreeTwo p ∈ actualGrading p ((1 : ℕ) + 1) := by
  change degreeOne p 0 * degreeOne p 1 ∈ actualGrading p ((1 : ℕ) + 1)
  exact SetLike.mul_mem_graded (A := actualGrading p) (i := 1) (j := 1)
    (degreeOne_mem p 0) (degreeOne_mem p 1)

theorem overlapOpen_isAffine (p : K × K) : IsAffineOpen (overlapOpen p) :=
  Proj.isAffineOpen_basicOpen (actualGrading p) (productDegreeTwo p)
    (product_degree p) (by decide)

def overlapDenominator (p : K × K) (d : R K) : Γ(ReesScheme p, overlapOpen p) :=
  overlapSectionsHom p (overlapCoeff p d)

theorem overlapTopCoeff (p : K × K) (d : R K) :
    (ReesScheme p).presheaf.map (homOfLE (show overlapOpen p ≤ ⊤ from le_top)).op
      (topCoeff p d) = overlapDenominator p d := by
  change (projection p).appLE ⊤ (overlapOpen p) le_top
    ((Scheme.ΓSpecIso (CommRingCat.of (R K))).inv d) = _
  exact Proj.toSpecCoeff_appLE_basicOpen (actualGrading p) (product_degree p) (by decide) d

theorem overlapSlice_eq_basicOpen (p : K × K) (d : R K) :
    overlapSlice p d = (ReesScheme p).basicOpen (overlapDenominator p d) := by
  change overlapOpen p ⊓ principalPreimage p d = _
  rw [principalPreimage_eq_basicOpen,
    ← Scheme.basicOpen_res (ReesScheme p) (topCoeff p d)
      (homOfLE (show overlapOpen p ≤ ⊤ from le_top)).op]
  exact congrArg (ReesScheme p).basicOpen (overlapTopCoeff p d)

theorem overlapSlice_isLocalization (p : K × K) (d : R K) :
    IsLocalization.Away (overlapDenominator p d)
      Γ(ReesScheme p, (ReesScheme p).basicOpen (overlapDenominator p d)) :=
  (overlapOpen_isAffine p).isLocalization_basicOpen (overlapDenominator p d)

theorem principal_two_chart_cover (p : K × K) (d : R K) :
    (⨆ i : Fin 2, chartSlice p i d) = principalPreimage p d := by
  refine le_antisymm (iSup_le fun i => inf_le_right) ?_
  intro z hz
  have htop : z ∈ ⨆ i : Fin 2, chartOpen p i := by
    rw [actual_two_chart_cover]
    exact Set.mem_univ z
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp htop
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ⟨hi, hz⟩⟩

theorem principal_two_chart_intersection (p : K × K) (d : R K) :
    chartSlice p 0 d ⊓ chartSlice p 1 d = overlapSlice p d := by
  change (chartOpen p 0 ⊓ principalPreimage p d) ⊓
    (chartOpen p 1 ⊓ principalPreimage p d) = overlapOpen p ⊓ principalPreimage p d
  rw [overlapOpen_eq_inf]
  ext z
  change ((z ∈ chartOpen p 0 ∧ z ∈ principalPreimage p d) ∧
    (z ∈ chartOpen p 1 ∧ z ∈ principalPreimage p d)) ↔
    (z ∈ chartOpen p 0 ∧ z ∈ chartOpen p 1) ∧ z ∈ principalPreimage p d
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
    fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩⟩

end
end EPIOneMarkedRees.IdealSections.Principal
