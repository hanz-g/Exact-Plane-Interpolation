import EPIPaperISexticOriginalCobleWNativePhysicalAtlasEdgesData
import EPIPaperISexticOriginalCobleWExplicitTargetTransitions

/-! Convert actual pointwise atlas edges to true target frame edges.
Take b and its actual local readback explicitly: neither this result
nor its type expands the chosen atlas's classical frame provider. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)

set_option maxRecDepth 1600 in
theorem original_Coble_W_explicit_target_transitions_from_atlas_frame_readbacks
    (S : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d)
    (E : OriginalCobleWNativePhysicalAtlasEdges K v p_z d S)
    (b : TargetFrames K v p_z d)
    (hb : ∀ (p : Cell.{u}) (i : S.ι p),
      restrictNativeFrame (B K v d) (homOfLE (S.L p i).inCell) (b p)=
        originalCobleWNativePhysicalCellFrame K v p_z d p (S.L p i)) :
    OriginalCobleWExplicitTargetTransitions K v p_z d b where
  vertical a k l := original_Coble_W_actual_target_edge_from_native_physical_refinements K v p_z d
    S.ι S.L b hb (a,k) (a,l) _ (E.vertical a k l)
  horizontal a a' l := original_Coble_W_actual_target_edge_from_native_physical_refinements K v p_z d
    S.ι S.L b hb (a,l) (a',l) _ (E.horizontal a a' l)

end EPIPaperISexticProj.E0AlgebraicSpecialization
