import EPISharedSpecMap
import EPIPaperISexticOriginalCobleGammaP20AStructuralReadback
import EPIPaperICobleStandardBinaryPolynomialProduct
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! A scheme morphism with the literal square readback on the original
torus Γ_A has the same square on the full original finite binary chart.
Use dominant scheme-morphism cancellation, not pointwise equality.
The target is its opposite-index chart (z=X₁/X₀). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)
omit [CharZero K] [IsAlgClosed K] in
private theorem actual_z_to_A_injective : Function.Injective (zToA K) := by
  intro a b h
  apply ratZ_injective K
  exact (RingHom.congr_fun (literalRatPointSource_comp_z K) a).symm.trans
    ((congrArg (literalRatPointSource K) h).trans
      (RingHom.congr_fun (literalRatPointSource_comp_z K) b))

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleGammaA_to_Z_dominant : IsDominant (M (zToA K)) := by
  apply (isDominant_iff (M (zToA K))).mpr
  change Dense (Set.range (PrimeSpectrum.comap (zToA K)))
  have h : (zToA K).ker = ⊥ := by
    apply le_antisymm
    · intro x hx
      exact Ideal.mem_bot.mpr ((actual_z_to_A_injective K)
        ((RingHom.mem_ker.mp hx).trans (map_zero (zToA K)).symm))
    · exact bot_le
  exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (zToA K)).mpr
    ((congrArg (fun J : Ideal (SrcZ K) => J ≤ nilradical (SrcZ K)) h).mpr bot_le)

private abbrev zSquare : K[X] →+* SrcZ K :=
  Polynomial.eval₂RingHom (algebraMap K (SrcZ K)) ((zCoord K)^2)
private abbrev aSquare : K[X] →+* SrcA K :=
  Polynomial.eval₂RingHom (algebraMap K (SrcA K)) ((aChartT K)^2)

omit [CharZero K] [IsAlgClosed K] in
private theorem actual_zSquare_compatible : (zToA K).comp (zSquare K)=aSquare K := by
  apply Polynomial.ringHom_ext
  · intro c
    change zToA K (zSquare K (Polynomial.C c))=aSquare K (Polynomial.C c)
    exact (congrArg (zToA K) (Polynomial.eval₂_C _ _)).trans
      (((zToAAlg K).commutes c).trans (Polynomial.eval₂_C _ _).symm)
  · change zToA K (zSquare K Polynomial.X)=aSquare K Polynomial.X
    exact (congrArg (zToA K) (Polynomial.eval₂_X _ _)).trans
      ((map_pow (zToA K) (zCoord K) 2).trans (Polynomial.eval₂_X _ _).symm)

theorem originalCobleGammaSeamSquare_on_full_Z_of_A
    (F : standardBinaryProj K ⟶ standardBinaryProj K)
    (hA : originalGammaAtoBinary K≫F=M (aSquare K)≫standardBinaryPolynomialChartArrow K 0) :
    standardBinaryChartArrow K 1≫F=M (zSquare K)≫standardBinaryPolynomialChartArrow K 0 := by
  let _ : IsDomain (SrcZ K) := Function.Injective.isDomain
    (zIso K).symm.toRingHom (zIso K).symm.injective
  let _ : IsDominant (M (zToA K)) := originalCobleGammaA_to_Z_dominant K
  have hZ : originalGammaAtoBinary K=M (zToA K)≫standardBinaryChartArrow K 1 :=
    original_Coble_Gamma_A_to_binary_via_actual_zToA K
  apply ext_of_isDominant (M (zToA K))
  calc
    _ = (M (zToA K)≫standardBinaryChartArrow K 1)≫F := (Category.assoc _ _ _).symm
    _ = originalGammaAtoBinary K≫F := congrArg (·≫F) hZ.symm
    _ = M (aSquare K)≫standardBinaryPolynomialChartArrow K 0 := hA
    _ = M ((zToA K).comp (zSquare K))≫standardBinaryPolynomialChartArrow K 0 :=
      congrArg (fun k => M k≫standardBinaryPolynomialChartArrow K 0) (actual_zSquare_compatible K).symm
    _ = (M (zToA K)≫M (zSquare K))≫standardBinaryPolynomialChartArrow K 0 :=
      congrArg (·≫standardBinaryPolynomialChartArrow K 0) (EPI.Shared.specMap_comp (zSquare K) (zToA K)).symm
    _ = _ := Category.assoc _ _ _

end EPIPaperISexticProj.E0AlgebraicSpecialization
