import EPIPaperISexticOriginalCobleDVRSecondWNativeLinearRowRange
import EPIPaperISexticOriginalCobleDVRSecondWAxisEulerProjection

/-! A normalized coordinate row supported on the same local original
W projection, with native index and both exact coefficient lifts
exposed. This is chart support in the literal native exceptional
fibre, not a surrogate model coordinate. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev A (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev j := originalCobleDVRSecondCenterAffineChart K v
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v
private abbrev W₀ (U : (Y K v).affineOpens) :=
  (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom
private abbrev V (U : (Y K v).affineOpens) (a b : D K v U) :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (D K v U))
    (MvPolynomial.C a*MvPolynomial.X (1 : Fin 2)+MvPolynomial.C b*MvPolynomial.X (0 : Fin 2))
private abbrev Z (i : Fin 2) := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) K) (MvPolynomial.X i)

structure OriginalCobleWLocalNativeEulerRow
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (P : pullback (j K v U) (p K v) ⟶ standardBinaryProj K)
    (i : Fin 2) (a b : D K v U) where
  left : A K v U
  right : A K v U
  index : actualReesIndex (I K v U)
  left_read : Ideal.Quotient.mk (I K v U) left = a
  right_read : Ideal.Quotient.mk (I K v U) right = b
  index_eq : index.val=left*s.val+right*t.val
  range_eq : @Scheme.Hom.opensRange _ _ (nativeExceptionalFibreChart (I K v U) index)
        (nativeExceptionalFibreChart_openImmersion (I K v U) index) =
      (W₀ K v U ≫ P) ⁻¹ᵁ Z K i

set_option maxRecDepth 1600 in
theorem original_Coble_W_local_native_Euler_row_of_linear_form_preimage
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (hI : I K v U = Ideal.span (insert t.val (Set.singleton s.val)))
    (ht : ∀ z : A K v U,s.val*z∈Ideal.span (Set.singleton t.val) → z∈Ideal.span (Set.singleton t.val))
    (hs : ∀ z : A K v U,t.val*z∈Ideal.span (Set.singleton s.val) → z∈Ideal.span (Set.singleton s.val))
    (P : pullback (j K v U) (p K v) ⟶ standardBinaryProj K)
    (E : standardBinaryProj (D K v U) ⟶ standardBinaryProj K) (hP : P=R.E.hom≫E)
    (i : Fin 2) (a b : D K v U) (hn : a ≠ 0 ∨ b ≠ 0)
    (hE : E ⁻¹ᵁ Z K i=V K v U a b) :
    Nonempty (OriginalCobleWLocalNativeEulerRow K v U t s P i a b) := by
  let F := W₀ K v U ≫ R.E.hom
  obtain ⟨a',b',r,ha,hb,hr,hR⟩ := original_Coble_W_native_linear_row_range_exists
    K v U t s R hI ht hs a b hn
  have h₀ : W₀ K v U ≫ P = F ≫ E :=
    (congrArg (fun z => W₀ K v U ≫ z) hP).trans (Category.assoc _ _ _).symm
  have h₁ : (W₀ K v U ≫ P) ⁻¹ᵁ Z K i=F ⁻¹ᵁ V K v U a b :=
    (congrArg (fun z => z ⁻¹ᵁ Z K i) h₀).trans
      ((Scheme.Hom.comp_preimage _ _ _).trans (congrArg (fun H => F ⁻¹ᵁ H) hE))
  exact ⟨⟨a',b',r,ha,hb,hr,hR.trans h₁.symm⟩⟩

set_option maxRecDepth 1600 in
theorem original_Coble_W_local_normalized_finite_axis_arrow
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (a : (D K v U)ˣ) (c δ : D K v U) :
    let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
    originalCobleDVRSecondW_axisEulerProjection K v U t s R a c δ false =
      R.E.hom ≫ (standardBinaryAffineNormalizeIso (D K v U) a c).hom ≫
      (standardBinaryEulerChangeIso (D K v U) δ).hom ≫ standardBinaryScalarProjection K (D K v U) := by
  let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  let N := (standardBinaryAffineNormalizeIso (D K v U) a c).hom
  let S := (standardBinaryEulerChangeIso (D K v U) δ).hom
  let G := standardBinaryScalarProjection K (D K v U)
  change (R.E.hom≫N≫S)≫G = R.E.hom≫N≫S≫G
  simp only [Category.assoc]

set_option maxRecDepth 1600 in
theorem original_Coble_W_local_normalized_reciprocal_axis_arrow
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (a : (D K v U)ˣ) (c δ : D K v U) :
    let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
    originalCobleDVRSecondW_axisEulerProjection K v U t s R a c δ true =
      R.E.hom ≫ (standardBinaryAffineNormalizeIso (D K v U) a c).hom ≫
      (standardBinaryEulerInfinityChangeIso (D K v U) δ).hom ≫ standardBinaryScalarProjection K (D K v U) := by
  let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  let N := (standardBinaryAffineNormalizeIso (D K v U) a c).hom
  let S := (standardBinaryEulerInfinityChangeIso (D K v U) δ).hom
  let G := standardBinaryScalarProjection K (D K v U)
  change (R.E.hom≫N≫S)≫G = R.E.hom≫N≫S≫G
  simp only [Category.assoc]

end EPIPaperISexticProj.E0AlgebraicSpecialization
