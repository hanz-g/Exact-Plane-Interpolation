import EPIPaperISexticOriginalCobleCubicBinaryPunctureNonvanishing
import EPIPaperISexticOriginalCobleCubicSquareActualPlaneSection
import EPIPaperISexticOriginalCobleHomogeneousFractionAllCharts

/-! Each original point of the binary P20 puncture lands in a genuine
old open where the same plane-framed cubic is invertible. The three
coordinate charts include both original axes. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev S := Proj (grade K)
private abbrev π := originalCobleGluedOldProjection K
private abbrev g := ((originalCobleStrictTransformIsoSource K).inv ≫ originalCobleActualStrictTransformInclusion K)
private abbrev n := literalSexticOriginalToPlane K
private abbrev P (i : Fin 3) := originalCobleCubicSquarePlaneOpen K i
private abbrev V (i : Fin 3) := Proj.basicOpen (grade K) (forms K i)

theorem original_coble_original_binary_to_old_projects_to_same_plane :
    g K ≫ π K = n K := by
  let e := originalCobleStrictTransformIsoSource K
  let j := originalCobleActualStrictTransformInclusion K
  let s := originalCobleActualStrictTransformToCurve K
  let q := literalSexticOriginalQuotientToPlane K
  let h := literalSexticOriginalToQuotient K
  have he : e.inv ≫ s = h :=
    (congrArg (fun f => e.inv ≫ f)
      (originalCobleStrictTransformIsoSource_over_curve K).symm).trans (e.inv_hom_id_assoc h)
  change (e.inv ≫ j) ≫ π K = h ≫ q
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => e.inv ≫ f) (originalCobleActualStrictTransformToCurve_over_plane K).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ q) he)))

abbrev originalCobleOldCubicOnProjectivePreimage
    (p : planeGrade K 3) (i : Fin 3) : Γ(Y K,(π K) ⁻¹ᵁ P K i) :=
  (π K).app (P K i) (originalCoblePlaneHomogeneousChartCoefficient K 3 p i)

theorem original_coble_cubic_on_true_binary_P20_puncture_lies_in_actual_old_unit_open
    (l : ActualE0PairIndex) (p : planeGrade K 3) (c : K) (hc : c ≠ 0)
    (hp : originalCobleCubicDehomPullback K p =
      Polynomial.C c * originalCobleCubicOtherBranchProduct K l)
    (x : S K) (hx : x ∈ Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K))
    (hOff : (g K) x ∈ originalCobleOldDensePuncture K) :
    ∃ i : Fin 3, (g K) x ∈
       (Y K).basicOpen (originalCobleOldCubicOnProjectivePreimage K p i) ⊓
         originalCobleOldDensePuncture K := by
  have hh : x ∈ (⨆ i : Fin 3, V K i) := (sextic_basicOpen_cover K).ge (Opens.mem_top x)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hh
  have hn : V K i ≤ (n K) ⁻¹ᵁ P K i :=
    (literalSexticOriginalToPlane_full_preimage K i).ge
  have hπ : (g K) ≫ π K = n K := original_coble_original_binary_to_old_projects_to_same_plane K
  let hV : V K i ≤ (g K) ⁻¹ᵁ ((π K) ⁻¹ᵁ P K i) :=
    (congrArg (fun m => V K i ≤ m ⁻¹ᵁ P K i) hπ).mpr hn
  let a : Γ(Proj (planeGrade K),P K i) := originalCoblePlaneHomogeneousChartCoefficient K 3 p i
  let C := originalCobleOldCubicOnProjectivePreimage K p i
  let C' := (g K).appLE ((π K) ⁻¹ᵁ P K i) (V K i) hV C
  let N := literalSexticSubstitution K p.val
  have hNum : N ∈ grade K (3 • (6 : ℕ)) := by
    change N ∈ grade K 18
    exact literalSexticSubstitution_homogeneous K 3 p.val p.property
  let b := Away.mk (grade K) (forms_grade K i) 3 N hNum
  have hRead : C' = Proj.awayToSection (grade K) (forms K i) b := by
    have hApp : (π K).app (P K i) ≫ (g K).appLE ((π K) ⁻¹ᵁ P K i) (V K i) hV =
        (n K).appLE (P K i) (V K i) hn :=
      (Scheme.Hom.comp_appLE (g K) (π K) _ _ hV).symm.trans
        (Scheme.Hom.congr_appLE _ hπ (P K i) (V K i) hV hn)
    have h₁ := ConcreteCategory.congr_hom hApp a
    let q := Away.mk (planeGrade K) (planeY_grade K i) 3 p.val
      (by simpa only [Nat.nsmul_eq_mul,mul_one] using p.property)
    have h₂ := originalCoblePlaneFraction_on_actual_normalization_standard_open K i q hn
    have h₃ := original_coble_actual_homogeneous_fraction_in_all_three_charts K i 3 p
      (by simpa only [Nat.nsmul_eq_mul,mul_one] using p.property) hNum
    exact h₁.trans (h₂.trans (congrArg (Proj.awayToSection (grade K) (forms K i)) h₃))
  have hFrac : (S K).basicOpen C' = V K i ⊓ Proj.basicOpen (grade K) N := by
    rw [hRead]
    change (S K).basicOpen (Proj.awayToSection (grade K) (forms K i)
      (Away.mk (grade K) (forms_grade K i) 3 N hNum)) = _
    rw [Proj.basicOpen_awayToSection_mk,Proj.basicOpen_mul]
  have hOn : x ∈ (S K).basicOpen C' := hFrac.symm ▸
    (Opens.mem_inf.mpr ⟨hi,original_coble_same_cubic_binary_nonvanishing_on_P20 K l p c hc hp hx⟩)
  have hPre := Scheme.basicOpen_appLE (g K) (V K i) ((π K) ⁻¹ᵁ P K i) hV C
  have hLoc : x ∈ V K i ⊓ (g K) ⁻¹ᵁ (Y K).basicOpen C := hPre ▸ hOn
  have hPull : x ∈ (g K) ⁻¹ᵁ (Y K).basicOpen C := (Opens.mem_inf.mp hLoc).2
  have hAt : (g K) x ∈ (Y K).basicOpen C := (Scheme.Hom.mem_preimage (g K)).mp hPull
  exact ⟨i,Opens.mem_inf.mpr ⟨hAt,hOff⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
