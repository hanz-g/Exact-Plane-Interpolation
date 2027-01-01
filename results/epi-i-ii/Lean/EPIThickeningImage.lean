import EPIDiskSectionResidue
import EPIEquationChange
import EPIReductionEquations

/-! The reduction of the actual marked line on each thickening is the
coefficient restriction. Its image is exactly the finite residue space. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (reduceMarks constantCoeff b)) (D : Div) (w : ℕ)

abbrev centres (b : Ten → PowerSeries K × PowerSeries K) := reduceMarks constantCoeff b

def read (e : Function.Injective (centres b)) (D : Div) (w : ℕ) :
    Global D b w →ₗ[K] Bin K :=
  (residueRows K D w).comp ((jetSpace D b w).subtype.comp (sectionsEquiv e D w).toLinearMap)

theorem read_range : LinearMap.range (read e D w) = residues D b w := by
  ext y
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,(sectionsEquiv e D w s).property,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨s,h⟩ := (sectionsEquiv e D w).surjective ⟨z,hz⟩
    exact ⟨s,congrArg (fun r : jetSpace D b w => residueRows K D w r.val) h⟩

def restrictTo : Global D b w →ₗ[K] Γ(strict (centres b) D,⊤) :=
  (planeEquiv e D).symm.toLinearMap.comp ((read e D w).codRestrict _ (by
    intro s
    apply residues_le_sections D b w
    rw [← read_range e]
    exact LinearMap.mem_range_self _ _))

theorem read_apply (s : Global D b w) :
    (planeEquiv e D (restrictTo e D w s)).val = read e D w s :=
  congrArg Subtype.val ((planeEquiv e D).apply_symm_apply _)

theorem pullback_realizes :
    ∃ A : TangentBase.Reduction (marks b w) (atZero K w) (centres b),
      IsClosedImmersion A.i ∧
      ∃ k : strict (centres b) D ≅ (pullback A.i).obj (strict (marks b w) D),
        ∀ s : Γ(strict (marks b w) D,⊤), restrictTo e D w s =
          k.inv.app ⊤ (pullTop A.i (strict (marks b w) D) s) := by
  obtain ⟨A⟩ := TangentBase.reduce_to (disk_sep e w) (central w b)
  have hs : Function.Surjective (atZero K w) := fun a => ⟨cut K w (C a),constantCoeff_C _⟩
  obtain ⟨k,r⟩ := change_read (atZero K w) (disk_sep e w) (separate e) A.i
    A.plane (central w b) D
  refine ⟨A,A.closed hs,k,fun s => (planeEquiv e D).injective (Subtype.ext ?_)⟩
  exact (read_apply e D w s).trans ((residue_value e D w s).trans (r s).symm)

end
end EPI.Incidence.Coble.TwoWeights.Disk
