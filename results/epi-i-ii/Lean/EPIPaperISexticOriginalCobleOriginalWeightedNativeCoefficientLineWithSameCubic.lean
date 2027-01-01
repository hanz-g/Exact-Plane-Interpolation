import EPIPaperISexticOriginalCobleOriginalCubicSquareOnOldGammaExceptionalUnion
import EPIPaperISexticOriginalCobleOldEiActualWeightedCoefficientNegativeHom
import EPIPaperISexticOriginalCobleOldEiActualWeightedCoefficientEqualityScalar

/-! Paper I §13.3: the same actual cubic trivialization of Γ+2E_i on the literal original union
is used for all weighted coefficient line factors, simultaneously. Every native section of the
literal coefficient line below t vanishes; at equality one actual frame reads the same scalar at
the two actual contacts. This makes no assumption that a section of the total family has yet
been compared to these weighted coefficient lines. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EPIPaperISexticProj
open Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev j (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev U_A := (originalCobleGluedOldProjection K) ⁻¹ᵁ Proj.basicOpen (planeGrade K) (planeY K 0)

theorem original_coble_weighted_native_coefficient_lines_same_actual_cubic
    (i : Fin 10) :
    ∃ (C : planeGrade K 3) (c : K), c ≠ 0 ∧
      originalCobleCubicAtNode K (originalCobleFinTenOrder i) C.val ≠ 0 ∧
      originalCobleCubicDehomPullback K C =
        Polynomial.C c * originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i) ∧
      let U := originalCobleOldCubicFrameNeighbourhood K i C
      let F := originalCobleOldSexticPulledArrow K
      let G := (D K i).sheafι ≫ originalCobleOldCubicSquarePulledArrow K C
      ∃ (a : Z K i ⟶ U.toScheme) (ha : a ≫ U.ι = j K i)
        (e : (O (Y K)).restrict U.ι ≅ ((D K i).sheaf).restrict U.ι)
        (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (j K i)).obj (D K i).sheaf),
        e.hom ≫ (restrictFunctor U.ι).map G = (restrictFunctor U.ι).map F ∧
        eZ = originalCobleOldCubicFrameOnUnionFromAmbient K i U a ha e ∧
        (∀ (t ell k : ℕ) (n : ℤ), ell < t →
          ∀ m : originalCobleOldEiActualWeightedSource K i (t-ell) t k ⟶
            originalCobleOldEiActualWeightedTarget K i n, m = 0) ∧
        (∀ (t k : ℕ) (n : ℤ),
          ∃ (b : E K i ⟶ (U_A K).toScheme) (hb : b ≫ (U_A K).ι = p K i),
          ∀ m : originalCobleOldEiActualWeightedSource K i 0 t k ⟶
              originalCobleOldEiActualWeightedTarget K i n,
            let eA := originalCobleOldEiWeightEqualityCanonicalFrame K i t k eZ
            let eB := originalCobleWholeOldEiPlaneFrameFromActualOpen K i n b hb
            let c : Γ(E K i,⊤) := (O (E K i)).unitHomEquivTop (eA.hom ≫ m ≫ eB.inv)
            (originalOldFibreSpecCoefficient (originalWholeOldExceptionalGammaPairPoint K i false)).hom c =
              (originalOldFibreSpecCoefficient (originalWholeOldExceptionalGammaPairPoint K i true)).hom c) := by
  obtain ⟨C,c,hc,hCn,hF,a,ha,e,eZ,he,heZ⟩ :=
    original_coble_single_cubic_square_trivialises_on_actual_Gamma_union_Ei K i
  refine ⟨C,c,hc,hCn,hF,a,ha,e,eZ,he,heZ,?_,?_⟩
  · intro t ell k n h m
    exact original_coble_actual_weighted_coefficient_Hom_zero_below_weight_t K i t ell k n h eZ m
  · intro t k n
    obtain ⟨b,hb,_,_⟩ := original_coble_whole_old_Ei_plane_twist_same_original_A_frame K i n
    exact ⟨b,hb,original_coble_actual_weight_t_same_scalar_in_the_two_actual_contacts K i t k n eZ b hb⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
