import EPIPaperISexticOriginalCobleWNativePhysicalCellCoverGluing

/-! Atlas data with a separate pointwise frame-agreement hypothesis. -/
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

private abbrev D₀ (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p
private abbrev e (p : Cell.{u}) (A : D₀ K v p_z d p) :=
  originalCobleWNativePhysicalCellFrame K v p_z d p A

structure OriginalCobleWNativePhysicalAtlas where
  ι : Cell.{u} → Type w
  L : ∀ p : Cell.{u}, ι p → D₀ K v p_z d p
  covers : ∀ p, C K v p_z p≤⨆ i : ι p,(L p i).physical
  agreement : ∀ (p : Cell.{u}) (i j : ι p) (x : W K v),
    x∈(L p i).physical⊓(L p j).physical →
      ∃ (T : (W K v).Opens) (h₀ : T≤(L p i).physical) (h₁ : T≤(L p j).physical),
        x∈T ∧
        restrictNativeFrame (B K v d) (homOfLE h₀) (e K v p_z d p (L p i)) =
        restrictNativeFrame (B K v d) (homOfLE h₁) (e K v p_z d p (L p j))

def originalCobleWNativePhysicalAtlasFrames (S : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d) :
    TargetFrames K v p_z d :=
  Classical.choose (original_Coble_W_target_frames_from_native_physical_cell_covers K v p_z d S.ι S.L S.covers S.agreement)

theorem original_Coble_W_native_physical_atlas_frames_read
    (S : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d) (p : Cell.{u}) (i : S.ι p) :
    restrictNativeFrame (B K v d) (homOfLE (S.L p i).inCell)
      (originalCobleWNativePhysicalAtlasFrames K v p_z d S p) = e K v p_z d p (S.L p i) :=
  Classical.choose_spec (original_Coble_W_target_frames_from_native_physical_cell_covers K v p_z d S.ι S.L S.covers S.agreement) p i
end EPIPaperISexticProj.E0AlgebraicSpecialization
