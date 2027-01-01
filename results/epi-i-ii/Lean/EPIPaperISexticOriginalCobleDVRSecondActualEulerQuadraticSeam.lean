import EPISharedSpecMap
import EPIPaperISexticOriginalCobleDVRSecondActualEulerGlobalSeamGraph
import EPIPaperISexticOriginalCobleGammaSeamSquareFinite
import EPIPaperICobleStandardBinarySquareChartTransport
import EPIPaperISexticOriginalCobleDVRSecondActualEulerBinaryProductIso

/-! The actual original closed seam, transported to the binary product
using the genuine original normalization, is the graph of the literal
quadratic map [X:Z]↦[Z²:X²]. The two full affine chart equations are
proved from the actual dense Γ_A scheme arrow and true Laurent
compatibility, not assumed as a product-coordinate model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev e := originalCobleStrictTransformIsoSource K
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev py := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev p := standardBinaryProjection K
private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)
theorem eulerSeam_base_projection : s K≫py K=(e K).hom := by
  let _ : IsIso (originalCobleDVRSecondOldClosureToOriginal K (v K)) :=
    originalCobleDVRSecondOldClosureToOriginal_isIso K (v K)
  change s K≫originalCobleDVRSecondGlobalWToGamma K (v K)≫(e K).hom=_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (·≫(e K).hom)
      (originalCobleDVRSecondCanonicalOldSeam_over_originalGamma K (v K))).trans
      (Category.id_comp _))

def originalCobleDVRSecondActualEulerSeamQuadraticMap : standardBinaryProj K ⟶ standardBinaryProj K :=
  (e K).inv≫s K≫pz K

private abbrev f := originalCobleDVRSecondActualEulerSeamQuadraticMap K

omit [CharZero K] [IsAlgClosed K] in
private theorem actual_Z_square_dehom :
    (standardBinaryDehom K 1).comp
      (Polynomial.eval₂RingHom (algebraMap K (SrcZ K)) ((zCoord K)^2)) =
      standardBinarySquarePolynomial K := by
  apply Polynomial.ringHom_ext
  · intro c
    change standardBinaryDehom K 1
      (Polynomial.eval₂RingHom (algebraMap K (SrcZ K)) ((zCoord K)^2) (Polynomial.C c)) =
        standardBinarySquarePolynomial K (Polynomial.C c)
    exact (congrArg (standardBinaryDehom K 1) (Polynomial.eval₂_C _ _)).trans
      ((standardBinaryDehom_coeff K 1 c).trans (Polynomial.eval₂_C _ _).symm)
  · change standardBinaryDehom K 1
      (Polynomial.eval₂RingHom (algebraMap K (SrcZ K)) ((zCoord K)^2) Polynomial.X) =
        standardBinarySquarePolynomial K Polynomial.X
    exact (congrArg (standardBinaryDehom K 1) (Polynomial.eval₂_X _ _)).trans
      ((map_pow (standardBinaryDehom K 1) (zCoord K) 2).trans
        ((congrArg (·^2) (standardBinaryDehom_rev K 1)).trans (Polynomial.eval₂_X _ _).symm))

theorem originalCobleDVRSecondActualEulerSeamQuadraticMap_Z :
    standardBinaryPolynomialChartArrow K 1≫f K =
      M (standardBinarySquarePolynomial K)≫standardBinaryPolynomialChartArrow K 0 := by
  have hA : originalGammaAtoBinary K≫f K =
      M (Polynomial.eval₂RingHom (algebraMap K (SrcA K)) ((aChartT K)^2))≫
        standardBinaryPolynomialChartArrow K 0 := by
    change (originalCobleGammaConormalAChart K≫(e K).hom)≫(e K).inv≫s K≫pz K=_
    rw [Category.assoc,(e K).hom_inv_id_assoc]
    exact originalCobleDVRSecondActualEulerProjection_GammaA_seam_square K
  have hz := originalCobleGammaSeamSquare_on_full_Z_of_A K (f K) hA
  let d := standardBinaryDehom K 1
  let b := Polynomial.eval₂RingHom (algebraMap K (SrcZ K)) ((zCoord K)^2)
  change (M d≫standardBinaryChartArrow K 1)≫f K=_
  calc
    _ = M d≫standardBinaryChartArrow K 1≫f K := Category.assoc _ _ _
    _ = M d≫M b≫standardBinaryPolynomialChartArrow K 0 := congrArg (M d≫·) hz
    _ = M (d.comp b)≫standardBinaryPolynomialChartArrow K 0 :=
      (Category.assoc _ _ _).symm.trans (congrArg (·≫standardBinaryPolynomialChartArrow K 0) (EPI.Shared.specMap_comp b d))
    _ = _ := congrArg (fun z => M z≫standardBinaryPolynomialChartArrow K 0) (actual_Z_square_dehom K)

theorem originalCobleDVRSecondActualEulerSeamQuadraticMap_X :
    standardBinaryPolynomialChartArrow K 0≫f K =
      M (standardBinarySquarePolynomial K)≫standardBinaryPolynomialChartArrow K 1 :=
  standardBinarySquare_on_X_of_Z K (f K) (originalCobleDVRSecondActualEulerSeamQuadraticMap_Z K)

theorem originalCobleDVRSecondActualEulerSeamQuadraticMap_is_graph :
    let a := (e K).inv≫s K≫(originalCobleDVRSecondActualEulerBinaryProductIso K).hom
    a≫pullback.fst (p K) (p K)=𝟙 (standardBinaryProj K) ∧
    a≫pullback.snd (p K) (p K)=f K := by
  let q := originalCobleDVRSecondGlobalWToGamma K (v K)
  let E := (originalCobleDVRSecondActualEulerBinaryProductIso K).hom
  let _ : IsIso (originalCobleDVRSecondOldClosureToOriginal K (v K)) :=
    originalCobleDVRSecondOldClosureToOriginal_isIso K (v K)
  have hs : s K≫q=𝟙 _ := originalCobleDVRSecondCanonicalOldSeam_over_originalGamma K (v K)
  constructor
  · change ((e K).inv≫s K≫E)≫pullback.fst (p K) (p K)=_
    calc
      _ = (e K).inv≫s K≫(E≫pullback.fst (p K) (p K)) := by simp only [Category.assoc]
      _ = (e K).inv≫s K≫py K := congrArg (fun z => (e K).inv≫s K≫z)
        (originalCobleDVRSecondActualEulerBinaryProductIso_y K)
      _ = (e K).inv≫(s K≫q)≫(e K).hom := by
        change (e K).inv≫s K≫q≫(e K).hom = _
        exact congrArg ((e K).inv≫·) (Category.assoc (s K) q (e K).hom).symm
      _ = (e K).inv≫(𝟙 _)≫(e K).hom := congrArg (fun r => (e K).inv≫r≫(e K).hom) hs
      _ = _ := (congrArg ((e K).inv≫·) (Category.id_comp ((e K).hom))).trans (e K).inv_hom_id
  · change ((e K).inv≫s K≫E)≫pullback.snd (p K) (p K)=_
    exact (by simp only [Category.assoc] :
      ((e K).inv≫s K≫E)≫pullback.snd (p K) (p K)=
        (e K).inv≫s K≫(E≫pullback.snd (p K) (p K))).trans
      (congrArg (fun z => (e K).inv≫s K≫z) (originalCobleDVRSecondActualEulerBinaryProductIso_z K))

end EPIPaperISexticProj.E0AlgebraicSpecialization
