import EPIPaperISexticOriginalCobleWCanonicalActualEulerPhysicalAtlas
import EPIPaperISexticOriginalCobleWActualGammaAReferenceVerticalWitnesses
import EPIPaperISexticOriginalCobleWNativePhysicalAtlasDenseEdge
import EPIPaperISexticOriginalCobleWActualVerticalEdgeCompletion

/-! The two actual Gamma_A reference witnesses determine the entire
vertical transition family of the actual W target frames, including
all off-A cells. Use actual integral W and the actual globally glued
native frame atlas, then exact model reversal/diagonal. No new
coordinate assumptions or nonempty model assumptions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev S (d : ℕ) := originalCobleWCanonicalActualEulerPhysicalAtlas K d
private abbrev c (a : Ax.{u}) (j : Fin 2) : Cell.{u} := (a,ULift.up j)
private abbrev H (a : Ax.{u}) (j k : Fin 2) := C K (v K) (z K) (c a j)⊓C K (v K) (z K) (c a k)
private abbrev u (d : ℕ) (a : Ax.{u}) (j k : Fin 2) : Γ((H K a j k).toScheme,⊤) :=
  ↑(originalCobleWNamedBidegreeModelVerticalUnit K (v K) (z K) a.down j k ^ (d/6))
private abbrev R (d : ℕ) (a : Ax.{u}) (j k : Fin 2) :=
  OriginalCobleWNativePhysicalEdgeReadback K (v K) (z K) d (S K d).ι (S K d).L (c a j) (c a k) (u K d a j k)


section
variable (v₀ : Fin 10 → K × K) (p_z : W K v₀ ⟶ Proj (grade K)) (d : ℕ)
  (A : OriginalCobleWNativePhysicalAtlas.{u,u} K v₀ p_z d)

private abbrev pair (a : Ax.{u}) (j k : Fin 2) :=
  (C K v₀ p_z (c a j) ⊓ C K v₀ p_z (c a k))

private abbrev unit (a : Ax.{u}) (j k : Fin 2) : Γ((pair K v₀ p_z a j k).toScheme,⊤) :=
  ↑(originalCobleWNamedBidegreeModelVerticalUnit K v₀ p_z a.down j k ^ (d/6))

private theorem from_reference (a : Ax.{u}) (j k : Fin 2)
    (h : (pair K v₀ p_z a j k : Set (W K v₀)).Nonempty →
      ∃ i₀ : A.ι (c a j), ∃ i₁ : A.ι (c a k),
        OriginalCobleWNativeReferenceVerticalPairWitness K v₀ p_z d a j k
          (A.L (c a j) i₀) (A.L (c a k) i₁)) :
    OriginalCobleWNativePhysicalEdgeReadback K v₀ p_z d A.ι A.L (c a j) (c a k)
      (unit K v₀ p_z d a j k) := by
  apply original_Coble_W_actual_atlas_pointwise_edge_from_one_nonempty_physical_witness
    K v₀ p_z d A (c a j) (c a k) (unit K v₀ p_z d a j k)
  intro he
  obtain ⟨i,i',T,l,l',n,w⟩ := h he
  exact ⟨i,i',T,l,l',n,w⟩
end

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_canonical_finite_vertical_forward (d : ℕ) :
    R K d (ULift.up 1) 0 1 :=
  from_reference K (v K) (z K) d (S K d) (ULift.up 1) 0 1
    (original_Coble_W_actual_finite_vertical_reference_witness K d)

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_canonical_reciprocal_vertical_reverse (d : ℕ) :
    R K d (ULift.up 0) 1 0 :=
  from_reference K (v K) (z K) d (S K d) (ULift.up 0) 1 0
    (original_Coble_W_actual_reciprocal_vertical_reference_witness K d)

theorem original_Coble_W_actual_canonical_vertical_forward
    (d : ℕ) (a : Ax.{u}) : R K d a 0 1 := by
  rcases a with ⟨a⟩
  fin_cases a
  · exact original_Coble_W_native_actual_vertical_edge_swap_from_model K (v K) (z K) d
      (S K d) (ULift.up 0) 1 0 (original_Coble_W_actual_canonical_reciprocal_vertical_reverse K d)
  · exact original_Coble_W_actual_canonical_finite_vertical_forward K d

theorem original_Coble_W_actual_canonical_vertical_all_edges
    (d : ℕ) (a : Ax.{u}) (j k : Fin 2) : R K d a j k :=
  original_Coble_W_native_actual_vertical_all_edges_from_forward K (v K) (z K) d
    (S K d) (original_Coble_W_actual_canonical_vertical_forward K d) a j k

end EPIPaperISexticProj.E0AlgebraicSpecialization
