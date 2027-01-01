import EPIPaperISexticOriginalCobleGammaP20DehomA
import EPIPaperISexticOriginalCobleOriginalGammaTwentyFactorDivisor

/-! The actual open A of the original Γ reads the literal binary P20/Z^20
as its same native old exceptional generator. The factorization is by
the actual Spec map of zToA and the actual normalization isomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalGammaAtoBinary :=
  originalCobleGammaConormalAChart K ≫ (originalCobleStrictTransformIsoSource K).hom

private abbrev zChart := Proj.awayι (grade K) (coordZ K) (coordZ_grade K) Nat.zero_lt_one
private abbrev zBase := Spec.map (CommRingCat.ofHom (zToA K))

theorem original_Coble_Gamma_A_to_binary_via_actual_zToA :
    originalGammaAtoBinary K = (zBase K) ≫ zChart K := by
  have h₁ : originalGammaAtoBinary K = literalSourceChartInclusion K 0 := by
    change (literalSourceChartInclusion K 0 ≫ (originalCobleStrictTransformIsoSource K).inv) ≫
      (originalCobleStrictTransformIsoSource K).hom = _
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have h₂ : (zBase K) ≫ zChart K = literalSourceChartInclusion K 0 :=
    Proj.SpecMap_awayMap_awayι (𝒜 := grade K)
      (coordZ_grade K) Nat.zero_lt_one (zOther_grade K) (A_factored K)
  exact h₁.trans h₂.symm

theorem original_Coble_Gamma_A_maps_into_binary_Z :
    ⊤ ≤ (originalGammaAtoBinary K) ⁻¹ᵁ Proj.basicOpen (grade K) (coordZ K) := by
  let Z := Proj.basicOpen (grade K) (coordZ K)
  have hZ : ⊤ ≤ (zChart K) ⁻¹ᵁ Z :=
    Proj.top_le_awayι_preimage_basicOpen (𝒜 := grade K) (coordZ_grade K) Nat.zero_lt_one
  have h : ⊤ ≤ ((zBase K) ≫ zChart K) ⁻¹ᵁ Z :=
    ((zBase K).preimage_top).ge.trans (((zBase K).preimage_mono hZ).trans
      (Scheme.Hom.comp_preimage (zBase K) (zChart K) Z).ge)
  exact (congrArg (fun f : Spec (CommRingCat.of (SrcA K)) ⟶ Proj (grade K) =>
    (⊤ : (Spec (CommRingCat.of (SrcA K))).Opens) ≤ f ⁻¹ᵁ Z)
    (original_Coble_Gamma_A_to_binary_via_actual_zToA K)).mpr h

theorem original_Coble_Gamma_A_native_P20_is_old_exceptional_generator :
    let Z := Proj.basicOpen (grade K) (coordZ K)
    let σ := (originalGammaAtoBinary K).appLE Z ⊤ (original_Coble_Gamma_A_maps_into_binary_Z K)
    σ (Proj.awayToSection (grade K) (coordZ K) (originalCobleGammaP20_Z_degreeZero K)) =
      originalCobleOldGammaTwentyFactorASection K := by
  let Z := Proj.basicOpen (grade K) (coordZ K)
  let f := originalGammaAtoBinary K
  let g := zBase K ≫ zChart K
  let R := originalCobleGammaP20_Z_degreeZero K
  have hf : ⊤ ≤ f ⁻¹ᵁ Z := original_Coble_Gamma_A_maps_into_binary_Z K
  have he : f = g := original_Coble_Gamma_A_to_binary_via_actual_zToA K
  have hg : ⊤ ≤ g ⁻¹ᵁ Z := (congrArg (fun h : Spec (CommRingCat.of (SrcA K)) ⟶ Proj (grade K) =>
    (⊤ : (Spec (CommRingCat.of (SrcA K))).Opens) ≤ h ⁻¹ᵁ Z) he).mp hf
  let a := Proj.awayToSection (grade K) (coordZ K) R
  change f.appLE Z ⊤ hf a = _
  calc
    _ = g.appLE Z ⊤ hg a := ConcreteCategory.congr_hom (@Scheme.Hom.congr_appLE _ _ f g he Z ⊤ hf hg) a
    _ = ((Scheme.ΓSpecIso (CommRingCat.of (SrcZ K))).inv ≫ (zBase K).appTop) R :=
      Proj.comp_awayι_appLE_awayToSection (𝒜 := grade K) (coordZ_grade K) Nat.zero_lt_one (zBase K) hg R
    _ = (Scheme.ΓSpecIso (CommRingCat.of (SrcA K))).inv (zToA K R) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (zToA K))) R).symm
    _ = _ := congrArg (fun x : SrcA K => (Scheme.ΓSpecIso (CommRingCat.of (SrcA K))).inv x)
      (originalCobleGammaP20_dehom_readback_on_A K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
