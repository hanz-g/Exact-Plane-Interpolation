import EPIPaperISexticOriginalCobleWNativeHorizontalRefinedCoeffEdge
import EPIPaperISexticOriginalCobleWActualEulerHorizontalRefinedCoeffWitness
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q₀ : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q₀
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev ρ {U V : (Y K).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K (v K) h).hom
private abbrev p₀ (a : Ax.{u}) : Cell.{u} := (ULift.up 1,a)
private abbrev p₁ (a : Ax.{u}) : Cell.{u} := (ULift.up 0,a)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev AChart := originalCobleGammaConormalAChart K
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev J (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (d : ℕ) (p : Cell.{u}) :=
  OriginalCobleWActualEulerFramedIndex K A Q₀ P₀ d p
private abbrev F (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (p_z : W K (v K) ⟶ Proj (grade K)) (d : ℕ)
    (p : Cell.{u}) (i : J K A Q₀ P₀ d p) :=
  originalCobleWActualEulerPhysicalFrameData K A Q₀ P₀ p_z d p i
private abbrev L (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :=
  originalCobleDVRActualGammaAFrameCommonSection K A V hV
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_Euler_horizontal_forward_edge_readback
    (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (p_z : W K (v K) ⟶ Proj (grade K)) (d : ℕ)
    (hA : pullback.snd (AChart K) (q K)≫p_z=originalCobleDVRActualGammaAFiniteEulerProjection K A Q₀)
    (a : Ax.{u}) :
    OriginalCobleWNativePhysicalEdgeReadback K (v K) p_z d (J K A Q₀ P₀ d) (F K A Q₀ P₀ p_z d)
      (p₀ a) (p₁ a)
      (↑(originalCobleWNamedBidegreeModelHorizontalUnit K (v K) p_z 1 0 a.down ^
        (6*(d : ℤ)-38*((d/6 : ℕ) : ℤ))) : Γ((C K (v K) p_z (p₀ a)⊓C K (v K) p_z (p₁ a)).toScheme,⊤)) :=
  original_Coble_W_native_horizontal_edge_from_refined_coeff_witness K (v K) p_z d (J K A Q₀ P₀ d) (F K A Q₀ P₀ p_z d) a
    (original_Coble_W_actual_Euler_horizontal_refined_coeff_witness K A Q₀ P₀ p_z d hA a)

end EPIPaperISexticProj.E0AlgebraicSpecialization
