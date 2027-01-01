import EPIPaperICobleStandardBinaryProductCells

/-! The polynomial cell is the literal intersection of the two
coordinate-open inverse images in the actual binary product square. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [CommRing K]
variable {W : Scheme.{u}} (py pz : W ⟶ standardBinaryProj K)
variable (h : IsPullback py pz (standardBinaryProjection K) (standardBinaryProjection K))

theorem standardBinaryProductCellArrow_range (i j : Fin 2) :
    (standardBinaryProductCellArrow K py pz h i j).opensRange =
      py ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) K) (MvPolynomial.X i) ⊓
      pz ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) K) (MvPolynomial.X j) := by
  let ci := standardBinaryPolynomialChartArrow K i
  let cj := standardBinaryPolynomialChartArrow K j
  let y := pullback.fst py ci
  let z := pullback.fst (y≫pz) cj
  let E := standardBinaryProductCellIso K py pz h i j
  let _ : IsOpenImmersion y := inferInstance
  let _ : IsOpenImmersion z := inferInstance
  have hR : Set.range (z≫y) = py ⁻¹' Set.range ci ∩ pz ⁻¹' Set.range cj := by
    ext w
    constructor
    · rintro ⟨u,hu⟩
      have hy : y (z u)=w := (Scheme.Hom.comp_apply z y u).symm.trans hu
      have hy₀ : w∈Set.range y := ⟨z u,hy⟩
      have hz₀ : z u∈Set.range z := ⟨u,rfl⟩
      have hy₁ : w∈py ⁻¹' Set.range ci := (congrArg (fun S => w∈S) (Scheme.Pullback.range_fst (f := py) (g := ci))).mp hy₀
      have hz₁ : (y≫pz) (z u)∈Set.range cj :=
        (congrArg (fun S => z u∈S) (Scheme.Pullback.range_fst (f := y≫pz) (g := cj))).mp hz₀
      have hz₂ : (y≫pz) (z u)=pz w :=
        (Scheme.Hom.comp_apply y pz (z u)).trans (congrArg pz hy)
      exact ⟨hy₁,(congrArg (fun a => a∈Set.range cj) hz₂).mp hz₁⟩
    · rintro ⟨hy,hz⟩
      have hy₀ : w∈Set.range y :=
        (congrArg (fun S => w∈S) (Scheme.Pullback.range_fst (f := py) (g := ci))).mpr hy
      obtain ⟨w₀,hw₀⟩ := hy₀
      have hz₀ : (y≫pz) w₀∈Set.range cj :=
        (congrArg (fun a => a∈Set.range cj)
          ((Scheme.Hom.comp_apply y pz w₀).trans (congrArg pz hw₀))).mpr hz
      have hz₁ : w₀∈Set.range z :=
        (congrArg (fun S => w₀∈S) (Scheme.Pullback.range_fst (f := y≫pz) (g := cj))).mpr hz₀
      obtain ⟨u,hu⟩ := hz₁
      exact ⟨u,(Scheme.Hom.comp_apply z y u).trans ((congrArg y hu).trans hw₀)⟩
  have hO : (z≫y).opensRange=py⁻¹ᵁ ci.opensRange ⊓ pz⁻¹ᵁ cj.opensRange := TopologicalSpace.Opens.ext hR
  change (E.hom≫z≫y).opensRange=_
  exact (Scheme.Hom.opensRange_comp_of_isIso E.hom (z≫y)).trans
    (hO.trans (congrArg₂ (· ⊓ ·)
      (congrArg (fun O => py⁻¹ᵁ O) (standardBinaryPolynomialChartArrow_range K i))
      (congrArg (fun O => pz⁻¹ᵁ O) (standardBinaryPolynomialChartArrow_range K j))))

end EPIPaperI.CobleSecondBlowupChart
