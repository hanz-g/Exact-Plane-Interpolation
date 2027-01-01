import EPIPaperISexticOriginalCobleWNativePhysicalCellFrameData
import EPIActualNativeRelativeOpenFrameIso

/-! Build all actual target Euler-cell frames from physical native
Rees frame data, not from an assertion of global triviality. The
overlap agreement is only required on true pointwise common physical
refinements. The global Euler projection and actual physical chart
cover are not manufactured here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeRelativeFrameGluing
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
private abbrev D (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p
private abbrev e (p : Cell.{u}) (A : D K v p_z d p) :=
  originalCobleWNativePhysicalCellFrame K v p_z d p A

theorem original_Coble_W_target_frames_from_native_physical_cell_covers
    (ι : Cell.{u} → Type w) (L : ∀ p : Cell.{u}, ι p → D K v p_z d p)
    (hC : ∀ p, C K v p_z p ≤ ⨆ i : ι p, (L p i).physical)
    (hEq : ∀ (p : Cell.{u}) (i j : ι p) (x : W K v),
      x∈(L p i).physical⊓(L p j).physical →
        ∃ (T : (W K v).Opens) (h₀ : T≤(L p i).physical) (h₁ : T≤(L p j).physical),
          x∈T ∧
          restrictNativeFrame (B K v d) (homOfLE h₀) (e K v p_z d p (L p i)) =
          restrictNativeFrame (B K v d) (homOfLE h₁) (e K v p_z d p (L p j))) :
    ∃ b : TargetFrames K v p_z d,
      ∀ (p : Cell.{u}) (i : ι p),
        restrictNativeFrame (B K v d) (homOfLE (L p i).inCell) (b p) =
          e K v p_z d p (L p i) := by
  classical
  have he (p : Cell.{u}) : ∃ b : O (C K v p_z p).toScheme ≅ (B K v d).restrict (C K v p_z p).ι,
      ∀ i : ι p, restrictNativeFrame (B K v d) (homOfLE (L p i).inCell) b =
        e K v p_z d p (L p i) :=
    exists_native_relative_frame_of_compatible_cover (B K v d) (C K v p_z p)
      (fun i => (L p i).physical) (fun i => (L p i).inCell) (hC p)
      (fun i => e K v p_z d p (L p i)) (fun i j =>
        actual_native_relative_frames_equal_of_physical_pair_refinements (B K v d)
          (L p i).physical (L p j).physical (e K v p_z d p (L p i)) (e K v p_z d p (L p j))
            (hEq p i j))
  choose b hb using he
  exact ⟨b,hb⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
