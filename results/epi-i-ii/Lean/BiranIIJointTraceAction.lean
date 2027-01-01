import BiranIIJointProjectiveMinimum
import BiranIINativeActualProjectiveMatrixGluing

/-! Paper II. Move a change of trace coordinates across the equality
    defining the seam. This leaves the inner marks fixed. The corner
    lower bound holds for every invertible identification of the binary
    spaces, including every projective gluing and every choice of scale. -/
namespace BiranII.JointGluing
open AlgebraicGeometry CategoryTheory
open BiranII.NativeMatrixMovedJetRows BiranII.NativeMatrixMovedTraceInvariants
open BiranII.NativeTopJetTraceMotion BiranII.NativeMatrixMovedMatchingMinimum
open BiranII.NativeRetainedBinaryProjectiveAutomorphism BiranII.NativeRetainedProjectiveTwistAction
open BiranII.NativeActualProjectiveMatrixGluing BiranII.ActualTauFirstAttachingTopForm
open BiranII.NativeTopJetTraceDefects Module LinearMap
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v w z
variable {k : Type u} [Field k]
variable {ι : Type v} [Fintype ι] {J : ι → Type w}
variable {V : Type z} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable (d : ι → ℕ) (n : ∀ i, J i → ℕ) (p : ∀ i, J i → k × k)
variable (r : ∀ i, V →ₗ[k] Layer k (d i))

def fixedSeamDimension (a : ∀ i, Layer k (d i) ≃ₗ[k] Layer k (d i)) : ℕ :=
  finrank k (multiSeam (fun i => (a i).toLinearMap.comp (r i))
    (fun i => topJetTrace (n i) (p i) (d i)))

theorem fixed_seam_dimension_eq (a : ∀ i, Layer k (d i) ≃ₗ[k] Layer k (d i)) :
    fixedSeamDimension d n p r a =
      (∑ i, fixedTraceBeta d n p i) +
        finrank k (accepted r (fun i =>
          (range (topJetTrace (n i) (p i) (d i))).map (a i).symm.toLinearMap) Finset.univ) := by
  let s := fun i => topJetTrace (n i) (p i) (d i)
  have e : multiSeam (fun i => (a i).toLinearMap.comp (r i)) s =
      multiSeam r (fun i => (a i).symm.toLinearMap.comp (s i)) := by
    ext ⟨v,b⟩
    rw [mem_multiSeam,mem_multiSeam]
    exact forall_congr' fun i => (a i).eq_symm_apply.symm
  unfold fixedSeamDimension
  rw [e,multi_dim]
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro i _
    have hk : ker ((a i).symm.toLinearMap.comp (s i)) = ker (s i) :=
      ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _)
    rw [hk]
    rfl
  · apply congrArg (fun W => finrank k (accepted r W Finset.univ))
    funext i
    exact LinearMap.range_comp _ _

theorem fixed_seam_lower_all [DecidableEq ι]
    (u : ℤ) (hu : bestCorner (outerCount r) (fun i => (fixedTraceCodim d n p i : ℤ))
      Finset.univ ∅ u) (a : ∀ i, Layer k (d i) ≃ₗ[k] Layer k (d i)) :
    u + ∑ i, (fixedTraceBeta d n p i : ℤ) ≤ (fixedSeamDimension d n p r a : ℤ) := by
  rw [fixed_seam_dimension_eq, Nat.cast_add, Nat.cast_sum]
  let W := fun i => (range (topJetTrace (n i) (p i) (d i))).map (a i).symm.toLinearMap
  have hc (i : ι) : codim (W i) = fixedTraceCodim d n p i := by
    simp only [codim,W,fixedTraceCodim,LinearEquiv.finrank_map_eq]
  obtain ⟨A,hA,hEq⟩ := hu.2
  have hLB := every_position r W Finset.univ ∅ A hA
  have hZero : zerosOn r (∅ : Finset ι) = (⊤ : Submodule k V) :=
    common_empty (fun i => ker (r i))
  simp only [hc,Finset.empty_union] at hLB
  unfold restrictedCount at hLB
  rw [hZero,inf_top_eq] at hLB
  simp only [Finset.empty_union] at hEq
  dsimp only [W] at hLB
  omega

variable [IsAlgClosed k] [CharZero k]
local notation "G" => (MvPolynomial.homogeneousSubmodule RetainedLabels k)

theorem native_binary_inverse (g : (k × k) ≃ₗ[k] (k × k)) (d : ℕ) :
    (actualRetainedProjectiveBinaryAction k g d).symm =
      actualRetainedProjectiveBinaryAction k g.symm d := by
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  apply LinearEquiv.ext
  intro c
  symm
  apply (LinearEquiv.eq_symm_apply _).mpr
  apply sub_eq_zero.mp
  apply (hom_zero_iff _).mpr
  intro z
  change valueMap k d z _ = 0
  rw [map_sub,sub_eq_zero]
  change homValue _ z = homValue c z
  rw [actual_retained_projective_binary_action_value,actual_retained_projective_binary_action_value,
    LinearEquiv.symm_apply_apply]

def realizedProjectiveSeam (q : MotionVariable ι → k) (m : ℕ) : Prop :=
    ∃ g : ι → ((k × k) ≃ₗ[k] (k × k)),
      (∀ i z, g i z = matrixMovedPoint q i z) ∧
      (∀ i, (actualRetainedProjectiveLinearIso k (g i)).hom ≫ Proj.toSpecCoeff (R := k) G =
        Proj.toSpecCoeff (R := k) G) ∧
      (∀ i, Nonempty (((Scheme.Modules.pullback (actualRetainedProjectiveLinearIso k (g i)).hom).obj
        (Proj.twistingSheaf G (d i : ℤ))) ≅ Proj.twistingSheaf G (d i : ℤ))) ∧
      fixedSeamDimension d n p r (fun i => actualRetainedProjectiveBinaryAction k (g i) (d i)) = m

theorem realized_projective_seam_of_big_cell [∀ i, Fintype (J i)] (q : MotionVariable ι → k) (hq : originalMotionBigCell q) :
    realizedProjectiveSeam d n p r q (matrixMovedSeamDim d n p r q) := by
  classical
  have h (i : ι) := actual_matrix_big_cell_native_gluing (n i) (p i) (d i) q hq i
  choose g hg _hbase _htwist hW using h
  refine ⟨g,hg,fun i => actual_retained_projective_linear_iso_ground k (g i),
    fun i => ⟨actualRetainedProjectiveTwistIso k (g i) (d i)⟩,?_⟩
  rw [actual_matrix_moved_seam_dim_big_cell d n p r q hq,fixed_seam_dimension_eq]
  apply congrArg (fun W => (∑ i, fixedTraceBeta d n p i) + finrank k (accepted r W Finset.univ))
  funext i
  rw [native_binary_inverse]
  exact (hW i).symm

end
end BiranII.JointGluing
