import BiranIINativeRetainedProjectiveTwistAction
import BiranIINativeMatrixMovedTraceInvariants

/-! The original general gluing is a genuine native attaching-line
isomorphism, not a substitute motion of an abstract trace. The inverse
of the actual moved point change induces the actual O(d) gluing on
retained P¹; its native binary form map differs from original
binaryMotion only by a nonzero scalar. Thus the actual native gluing
image is the very same matrix-moved top-jet trace image. -/
namespace BiranII.NativeActualProjectiveMatrixGluing
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.ActualTauFirstAttachingTopForm
open BiranII.NativeRetainedBinaryProjectiveAutomorphism
open BiranII.NativeRetainedProjectiveTwistAction
open BiranII.NativeActualPointMotionBigCell BiranII.NativeActualZoomedJetMotion
open BiranII.NativeTopJetTraceMotion BiranII.NativeMatrixMovedJetRows BiranII.NativeMatrixMovedTraceInvariants
open LinearMap Module
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k]

def actualZoomedPointLinearEquiv (a b t : k) (ht : t ≠ 0) (u : k) (hu : u ≠ 0) :
    (k × k) ≃ₗ[k] (k × k) :=
  LinearEquiv.ofBijective (zoom u (pointMotion a b t ht).symm) (zoom_bijective hu _)

theorem actual_zoomed_point_linear_equiv_symm (a b t : k) (ht : t ≠ 0) (u : k) (hu : u ≠ 0)
    (z : k × k) :
    (actualZoomedPointLinearEquiv a b t ht u hu).symm z =
      u⁻¹ • (pointMotion a b t ht) z := by
  let g := actualZoomedPointLinearEquiv a b t ht u hu
  apply g.injective
  rw [g.apply_symm_apply]
  change z = u • ((pointMotion a b t ht).symm (u⁻¹ • (pointMotion a b t ht) z))
  rw [(pointMotion a b t ht).symm.map_smul,LinearEquiv.symm_apply_apply,smul_smul,mul_inv_cancel₀ hu,one_smul]

theorem actual_zoomed_inverse_native_projective_action [Infinite k]
    (d : ℕ) (a b t : k) (ht : t ≠ 0) (u : k) (hu : u ≠ 0) (c : Layer k d) :
    actualRetainedProjectiveBinaryAction k (actualZoomedPointLinearEquiv a b t ht u hu).symm d c =
      (u⁻¹)^d • binaryMotion (d+1) a b t ht c := by
  apply sub_eq_zero.mp
  apply (hom_zero_iff _).mpr
  intro z
  change valueMap k d z
    (actualRetainedProjectiveBinaryAction k (actualZoomedPointLinearEquiv a b t ht u hu).symm d c -
      (u⁻¹)^d • binaryMotion (d+1) a b t ht c) = 0
  rw [map_sub,sub_eq_zero,(valueMap k d z).map_smul]
  change homValue
      (actualRetainedProjectiveBinaryAction k (actualZoomedPointLinearEquiv a b t ht u hu).symm d c) z =
    (u⁻¹)^d * homValue (binaryMotion (d+1) a b t ht c) z
  rw [actual_retained_projective_binary_action_value,actual_zoomed_point_linear_equiv_symm,
    hom_smul,(point_motion d a b t ht) c z]

theorem actual_zoomed_marked_native_gluing_range [Infinite k]
    {J : Type w} (n : J → ℕ) (p : J → k × k) (d : ℕ)
    (a b t : k) (ht : t ≠ 0) (u : k) (hu : u ≠ 0) :
    range (topJetTrace n (zoomedMarks p a b t ht u) d) =
      (range (topJetTrace n p d)).map
        (actualRetainedProjectiveBinaryAction k (actualZoomedPointLinearEquiv a b t ht u hu).symm d).toLinearMap := by
  rw [actual_zoomed_top_jet_trace_motion n p d a b t ht u hu]
  let W := range (topJetTrace n p d)
  let e := actualRetainedProjectiveBinaryAction k (actualZoomedPointLinearEquiv a b t ht u hu).symm d
  let g := binaryMotion (d+1) a b t ht
  let h : k := (u⁻¹)^d
  have hh : h ≠ 0 := pow_ne_zero _ (inv_ne_zero hu)
  have he (c : Layer k d) : e c = h • g c :=
    actual_zoomed_inverse_native_projective_action d a b t ht u hu c
  change W.map g.toLinearMap = W.map e.toLinearMap
  ext z
  constructor
  · rintro ⟨c,hc,rfl⟩
    refine ⟨h⁻¹ • c,W.smul_mem _ hc,?_⟩
    change e (h⁻¹ • c) = g c
    rw [he,g.map_smul,smul_smul,mul_inv_cancel₀ hh,one_smul]
  · rintro ⟨c,hc,rfl⟩
    refine ⟨h • c,W.smul_mem _ hc,?_⟩
    change g (h • c) = e c
    rw [he,g.map_smul]

variable {ι : Type v} {J : Type w}
local notation "G" => (MvPolynomial.homogeneousSubmodule RetainedLabels k)
theorem actual_matrix_big_cell_native_gluing [IsAlgClosed k] [CharZero k]
    (n : J → ℕ) (p : J → k × k) (d : ℕ)
    (q : MotionVariable ι → k) (hq : originalMotionBigCell q) (i : ι) :
    let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
    ∃ (g : (k × k) ≃ₗ[k] (k × k)),
      (∀ z : k × k,g z = matrixMovedPoint q i z) ∧
      ((actualRetainedProjectiveLinearIso k g.symm).hom ≫ Proj.toSpecCoeff (R := k) G =
        Proj.toSpecCoeff (R := k) G) ∧
      Nonempty (((Scheme.Modules.pullback (actualRetainedProjectiveLinearIso k g.symm).hom).obj
        (Proj.twistingSheaf G (d : ℤ))) ≅ Proj.twistingSheaf G (d : ℤ)) ∧
      range (topJetTrace n (fun a => matrixMovedPoint q i (p a)) d) =
        (range (topJetTrace n p d)).map (actualRetainedProjectiveBinaryAction k g.symm d).toLinearMap := by
  intro infK
  let _ : Infinite k := infK
  obtain ⟨a,b,t,u,ht,hu,hMove⟩ := actual_invertible_point_change_on_big_cell
    (q (i,0,0)) (q (i,0,1)) (q (i,1,0)) (q (i,1,1)) (hq i).1 (hq i).2
  let g := actualZoomedPointLinearEquiv a b t ht u hu
  have hG (z : k × k) : g z = matrixMovedPoint q i z := hMove z
  refine ⟨g,hG,actual_retained_projective_linear_iso_ground k g.symm,
    ⟨actualRetainedProjectiveTwistIso k g.symm d⟩,?_⟩
  have hMarks : (fun a => matrixMovedPoint q i (p a)) = zoomedMarks p a b t ht u :=
    funext fun aa => (hMove (p aa)).symm
  rw [hMarks]
  exact actual_zoomed_marked_native_gluing_range n p d a b t ht u hu
end
end BiranII.NativeActualProjectiveMatrixGluing
