import EPIPaperISexticOriginalCobleWNativeHomGeometry
import EPIPaperISexticOriginalCobleGammaConormalAChartRange

/-! The entire true differing horizontal Euler-axis edge lies over
original Γ_A, since the literal original A is X² Z⁴. This is the
actual original Γ inclusion, not a product chart approximation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra originalCobleGammaConormalAChart_isOpenImmersion
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev p_y := originalCobleDVRSecondWToBinaryGamma K v
private abbrev q := originalCobleDVRSecondGlobalWToGamma K v
private abbrev r := (originalCobleStrictTransformIsoSource K).hom
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev l₀ (a : Ax.{u}) : Cell.{u} := (ULift.up 1,a)
private abbrev l₁ (a : Ax.{u}) : Cell.{u} := (ULift.up 0,a)

theorem original_Coble_W_actual_different_horizontal_edge_over_GammaA
    (a : Ax.{u}) (x : W K v) (hx : x∈C K v p_z (l₀ a)⊓C K v p_z (l₁ a)) :
    q K v x∈Set.range (originalCobleGammaConormalAChart K) := by
  have hX : p_y K v x∈Xo K 0 := (Scheme.Hom.mem_preimage (p_y K v)).mp hx.2.1
  have hZ : p_y K v x∈Xo K 1 := (Scheme.Hom.mem_preimage (p_y K v)).mp hx.1.1
  have hA : p_y K v x∈Proj.basicOpen (grade K) (formA K) :=
    (congrArg (fun B => p_y K v x∈B) (originalCobleGammaBinaryCover_A_overlap K)).mpr ⟨hX,hZ⟩
  have h' : q K v x∈(r K)⁻¹ᵁ Proj.basicOpen (grade K) (formA K) := by
    apply (Scheme.Hom.mem_preimage (r K)).mpr
    exact (congrArg (fun z => z∈Proj.basicOpen (grade K) (formA K))
      (Scheme.Hom.comp_apply (q K v) (r K) x)).mp hA
  exact Scheme.Hom.mem_opensRange.mp ((congrArg (fun B => q K v x∈B)
    (originalCobleGammaConormalAChart_range_binary K)).mpr h')
end EPIPaperISexticProj.E0AlgebraicSpecialization
