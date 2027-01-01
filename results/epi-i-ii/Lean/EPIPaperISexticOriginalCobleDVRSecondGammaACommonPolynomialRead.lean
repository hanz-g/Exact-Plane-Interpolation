import EPIPaperISexticOriginalCobleGammaP20AStructuralReadback
import EPIPaperISexticOriginalCobleDVRSecondAxisNativePoleRead

/-! On the very same actual original Gamma_A, every finite binary chart
polynomial has its native coefficient readback after restriction to an
actual affine second-centre chart. The comparison is via the literal
Spec map of zToA; it needs the actual Gamma arrow, not equal ranges. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev S := Proj (grade K)
private abbrev Z := Proj.basicOpen (grade K) (coordZ K)
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev f (U : (Y K v).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K v U

theorem originalCobleDVRSecondAxisNativeChartRead_from_actual_GammaA
    (U : (Y K v).affineOpens) (r : SrcA K →+* D K v U)
    (hr : Spec.map (CommRingCat.ofHom r) ≫ originalCobleGammaConormalAChart K =
      originalCobleDVRSecondCenterAffineChart K v U)
    (V : (S K).Opens)
    (hV : ⊤ ≤ (f K v U) ⁻¹ᵁ V) (hZ : V ≤ Z K)
    (a : SrcZ K) :
    originalCobleDVRSecondAxisNativeChartRead K v U V hV 1 hZ a =
      r (zToA K a) := by
  let ψ := f K v U
  let B := CommRingCat.of (D K v U)
  let β := Spec.map (CommRingCat.ofHom r)
  let z := CommRingCat.ofHom (zToA K)
  let ρ := CommRingCat.ofHom r
  let c := Proj.awayι (grade K) (coordZ K) (coordZ_grade K) Nat.zero_lt_one
  let b := Spec.map (z ≫ ρ)
  have h₀ : β ≫ originalGammaAtoBinary K = ψ :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun j => j ≫ (originalCobleStrictTransformIsoSource K).hom) hr)
  have h₁ : ψ = b ≫ c := by
    exact h₀.symm.trans ((congrArg (fun j => β ≫ j)
      (original_Coble_Gamma_A_to_binary_via_actual_zToA K)).trans
      ((Category.assoc β (Spec.map z) c).symm.trans
        (congrArg (fun j => j ≫ c) (Spec.map_comp z ρ).symm)))
  have hf : (⊤ : (Spec B).Opens) ≤ ψ ⁻¹ᵁ Z K :=
    hV.trans (ψ.preimage_mono hZ)
  have hb : (⊤ : (Spec B).Opens) ≤ (b ≫ c) ⁻¹ᵁ Z K :=
    (congrArg (fun j : Spec B ⟶ S K => (⊤ : (Spec B).Opens) ≤ j ⁻¹ᵁ Z K) h₁).mp hf
  let s := Proj.awayToSection (grade K) (coordZ K) a
  have hres : (S K).presheaf.map (homOfLE hZ).op ≫ ψ.appLE V ⊤ hV =
      ψ.appLE (Z K) ⊤ hf := ψ.map_appLE hV (homOfLE hZ).op
  have hs : ψ.appLE (Z K) ⊤ hf s = (Scheme.ΓSpecIso B).inv (r (zToA K a)) := by
    calc
      _ = (b ≫ c).appLE (Z K) ⊤ hb s :=
        ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ h₁ (Z K) ⊤ hf hb) s
      _ = ((Scheme.ΓSpecIso (CommRingCat.of (SrcZ K))).inv ≫ b.appTop) a :=
        Proj.comp_awayι_appLE_awayToSection (𝒜 := grade K) (coordZ_grade K) Nat.zero_lt_one b hb a
      _ = _ :=
        (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (z ≫ ρ)) a).symm
  change (Scheme.ΓSpecIso B).hom (ψ.appLE V ⊤ hV ((S K).presheaf.map (homOfLE hZ).op s)) = _
  exact (congrArg (Scheme.ΓSpecIso B).hom
    ((ConcreteCategory.congr_hom hres s).trans hs)).trans
    (Iso.inv_hom_id_apply _ _)

omit [CharZero K] [IsAlgClosed K] in
private theorem actual_standard_binary_homogenize_Z :
    standardBinaryHomogenizeChart K 1 = (zPoly K).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro c
    change Polynomial.eval₂RingHom (algebraMap K (SrcZ K))
      (TauCeti.MvPolynomial.awayXRatio (R := K) (1 : Fin 2) (1 : Fin 2).rev)
      (Polynomial.C c) = Polynomial.aeval (zCoord K) (Polynomial.C c)
    exact (Polynomial.eval₂_C _ _).trans (Polynomial.aeval_C _ _).symm
  · change Polynomial.eval₂RingHom (algebraMap K (SrcZ K))
      (TauCeti.MvPolynomial.awayXRatio (R := K) (1 : Fin 2) (1 : Fin 2).rev)
      Polynomial.X = Polynomial.aeval (zCoord K) Polynomial.X
    exact (Polynomial.eval₂_X _ _).trans (Polynomial.aeval_X _).symm

theorem originalCobleDVRSecondAxisNativePolyRead_from_actual_GammaA
    (U : (Y K v).affineOpens) (r : SrcA K →+* D K v U)
    (hr : Spec.map (CommRingCat.ofHom r) ≫ originalCobleGammaConormalAChart K =
      originalCobleDVRSecondCenterAffineChart K v U)
    (V : (S K).Opens)
    (hV : ⊤ ≤ (f K v U) ⁻¹ᵁ V) (hZ : V ≤ Z K) (p : K[X]) :
    originalCobleDVRSecondAxisNativePolyRead K v U V hV 1 hZ p =
      r (actualAChartXZPolynomial K p) := by
  change originalCobleDVRSecondAxisNativeChartRead K v U V hV 1 hZ
    (standardBinaryHomogenizeChart K 1 p) = _
  rw [actual_standard_binary_homogenize_Z K]
  exact originalCobleDVRSecondAxisNativeChartRead_from_actual_GammaA K v U r hr V hV hZ (zPoly K p)

end EPIPaperISexticProj.E0AlgebraicSpecialization
