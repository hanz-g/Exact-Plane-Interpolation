import EPISharedSpecMap
import EPIPaperISexticOriginalCobleDVRSecondActualEulerQuadraticSeam
import EPIPaperICobleActualSquareGraphEval

/-! The actual original closed Γ seam has on the actual finite
Euler cell C_{1,0} the scheme equation z-y², not merely the
pointwise equality. Both projections and the affine open
pullback square are computed on the genuine original W. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart TopologicalSpace
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Γ₀ := OriginalCobleActualStrictTransform K
private abbrev e := originalCobleStrictTransformIsoSource K
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)
private abbrev py := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev c := originalCobleDVRSecondActualEulerPolynomialCell K 1 0
private abbrev x := standardBinaryPolynomialChartArrow K 1
private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)

abbrev originalCobleDVRSecondActualEulerFiniteSeamCellArrow :
    Spec (CommRingCat.of (K[X])) ⟶ Spec (CommRingCat.of ((K[X])[X])) :=
  M (eulerSquareGraphEval K)
abbrev originalCobleDVRSecondActualEulerFiniteSeamGammaChart :
    Spec (CommRingCat.of (K[X])) ⟶ Γ₀ K :=
  x K≫(e K).inv
private abbrev a := originalCobleDVRSecondActualEulerFiniteSeamCellArrow K
private abbrev b := originalCobleDVRSecondActualEulerFiniteSeamGammaChart K

/-- The square formula on a pair of opposite charts gives the whole
Cartesian square. Its first projection already bounds the inverse image
of the cell. The graph supplies the reverse inclusion. -/
theorem squareGraphCell (i j : Fin 2)
    (hsq : standardBinaryPolynomialChartArrow K i ≫ originalCobleDVRSecondActualEulerSeamQuadraticMap K =
      M (standardBinarySquarePolynomial K) ≫ standardBinaryPolynomialChartArrow K j) :
    IsPullback (M (eulerSquareGraphEval K)) (standardBinaryPolynomialChartArrow K i ≫ (e K).inv)
      (originalCobleDVRSecondActualEulerPolynomialCell K i j) (s K) := by
  let X := standardBinaryPolynomialChartArrow K i
  let B := X ≫ (e K).inv
  let C := originalCobleDVRSecondActualEulerPolynomialCell K i j
  let A := M (eulerSquareGraphEval K)
  let _ : IsOpenImmersion B := IsOpenImmersion.comp X (e K).inv
  have hB : B ≫ (e K).hom = X := by
    change (X ≫ (e K).inv) ≫ (e K).hom = X
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h : B ≫ s K = A ≫ C := by
    apply (originalCobleDVRSecondActualEulerBinaryProduct_cartesian K).hom_ext
    · have hid : Spec.map (CommRingCat.ofHom (RingHom.id (K[X]))) = 𝟙 (Spec (CommRingCat.of (K[X]))) :=
        (congrArg Spec.map (CommRingCat.ofHom_id (R := K[X]))).trans
          (Spec.map_id (CommRingCat.of (K[X])))
      rw [Category.assoc, eulerSeam_base_projection, hB, Category.assoc]
      change X = M (eulerSquareGraphEval K) ≫
        originalCobleDVRSecondActualEulerPolynomialCell K i j ≫ py K
      rw [originalCobleDVRSecondActualEulerPolynomialCell_y, ← Category.assoc,
        EPI.Shared.specMap_comp, eulerSquareGraphEval_y, hid, Category.id_comp]
    · have hZ : (B ≫ s K) ≫ pz K = X ≫ originalCobleDVRSecondActualEulerSeamQuadraticMap K := by
        change ((X ≫ (e K).inv) ≫ s K) ≫ pz K = X ≫ ((e K).inv ≫ s K ≫ pz K)
        simp only [Category.assoc]
      refine (hZ.trans hsq).trans ?_
      change _ = (M (eulerSquareGraphEval K) ≫
        originalCobleDVRSecondActualEulerPolynomialCell K i j) ≫ pz K
      rw [Category.assoc, originalCobleDVRSecondActualEulerPolynomialCell_z, ← Category.assoc,
        EPI.Shared.specMap_comp, eulerSquareGraphEval_z]
      rfl
  refine IsOpenImmersion.isPullback A B C (s K) h ?_
  let D (r : Fin 2) := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) K)
    (MvPolynomial.X r : MvPolynomial (Fin 2) K)
  have hBRange : B.opensRange = (e K).hom ⁻¹ᵁ D i :=
    (Scheme.Hom.opensRange_comp X (e K).inv).trans
      ((congrArg ((e K).inv ''ᵁ ·) (standardBinaryPolynomialChartArrow_range K i)).trans
        (Scheme.Hom.inv_image (e K) (D i)))
  apply le_antisymm
  · rw [hBRange, ← eulerSeam_base_projection K]
    change s K ⁻¹ᵁ (originalCobleDVRSecondActualEulerPolynomialCell K i j).opensRange ≤
      s K ⁻¹ᵁ (py K ⁻¹ᵁ D i)
    rw [originalCobleDVRSecondActualEulerPolynomialCell_range]
    exact fun _ hp => hp.1
  · intro p hp
    obtain ⟨t,rfl⟩ := Scheme.Hom.mem_opensRange.mp hp
    exact (Scheme.Hom.mem_preimage (s K)).mpr (Scheme.Hom.mem_opensRange.mpr
      ⟨A t, (Scheme.Hom.comp_apply A C t).symm.trans
        ((congrArg (fun f => f t) h.symm).trans (Scheme.Hom.comp_apply B (s K) t))⟩)

theorem originalCobleDVRSecondActualEulerFiniteSeamCell_comm :
    b K ≫ s K = a K ≫ c K :=
  (squareGraphCell K 1 0 (originalCobleDVRSecondActualEulerSeamQuadraticMap_Z K)).w.symm

theorem originalCobleDVRSecondActualEulerFiniteSeamCell_cartesian :
    IsPullback (a K) (b K) (c K) (s K) :=
  squareGraphCell K 1 0 (originalCobleDVRSecondActualEulerSeamQuadraticMap_Z K)

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleDVRSecondActualEulerFiniteSeamCell_native_kernel :
    RingHom.ker (eulerSquareGraphEval K)=
      Ideal.span (Set.singleton (Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2))) :=
  eulerSquareGraphEval_kernel K

end EPIPaperISexticProj.E0AlgebraicSpecialization
