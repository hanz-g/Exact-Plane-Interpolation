import BiranIINativeMatrixMovedJetRows
import BiranIINativeActualJetSeamConstraint
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Polynomial matrix of the genuine matching block on the actual
outer sections and all actual inner polynomial coefficients. The
jet row is the already defined original atSites Hasse polynomial;
the seam row is the fixed original outer restriction minus the literal
top layer. Explicit flattening and unflattening identifies the
specialized matrix kernel with the original multiSeam for each matrix
tuple, without an asserted comparison hypothesis. -/
namespace BiranII.NativeMatrixMovedMatchingBlock
open BiranII BiranII.NativeTopJetTraceMotion BiranII.NativeActualJetSeamConstraint
open BiranII.NativeMatrixMovedJetRows
open LinearMap Matrix
set_option autoImplicit false
noncomputable section
universe u v w z z'
variable {k : Type u} [Field k] {ι : Type v} {J : ι → Type w}
variable {V : Type z} [AddCommGroup V] [Module k V]
variable {B : Type z'} [Fintype B]

abbrev MatchingColumn (B : Type z') (d : ι → ℕ) :=
  B ⊕ (Σ i, Σ m : Fin (d i+1), Fin (m.val+1))
abbrev MatchingRow (d : ι → ℕ) (n : ∀ i, J i → ℕ) :=
  (Σ i, Σ a : J i, Σ e : Fin (n i a), Fin (e.val+1)) ⊕ (Σ i, Fin (d i+1))

def matchingSourceEquiv (b : Module.Basis B k V) (d : ι → ℕ) :
    (MatchingColumn B d → k) ≃ₗ[k] (V × (∀ i, Lower k (d i+1))) where
  toFun x := (b.equivFun.symm (fun j => x (.inl j)),
    fun i m l => x (.inr ⟨i,m,l⟩))
  invFun x := Sum.elim (b.equivFun x.1) (fun a => x.2 a.1 a.2.1 a.2.2)
  left_inv x := by
    funext j
    cases j with
    | inl j => exact congrFun (b.equivFun.apply_symm_apply (fun l => x (.inl l))) j
    | inr j => rcases j with ⟨i,m,l⟩; rfl
  right_inv x := Prod.ext (b.equivFun.symm_apply_apply x.1) rfl
  map_add' x y := Prod.ext (b.equivFun.symm.map_add (fun j => x (.inl j)) (fun j => y (.inl j))) rfl
  map_smul' a x := Prod.ext (b.equivFun.symm.map_smul a (fun j => x (.inl j))) rfl

def matchingTargetEquiv (d : ι → ℕ) (n : ∀ i, J i → ℕ) :
    ((∀ i, Targets k (n i)) × (∀ i, Layer k (d i))) ≃ₗ[k] (MatchingRow d n → k) where
  toFun x := Sum.elim (fun a => x.1 a.1 a.2.1 a.2.2.1 a.2.2.2)
    (fun a => x.2 a.1 a.2)
  invFun x := (fun i a e j => x (.inl ⟨i,a,e,j⟩),fun i j => x (.inr ⟨i,j⟩))
  left_inv x := Prod.ext rfl rfl
  right_inv x := by
    funext a
    cases a with
    | inl a => rcases a with ⟨i,j,e,l⟩; rfl
    | inr a => rcases a with ⟨i,l⟩; rfl
  map_add' x y := by
    funext a
    cases a <;> rfl
  map_smul' c x := by
    funext a
    cases a <;> rfl

variable (b : Module.Basis B k V) (d : ι → ℕ)
variable (n : ∀ i, J i → ℕ) (p : ∀ i, J i → k × k)
variable (r : ∀ i, V →ₗ[k] Layer k (d i))

def matchingCoordinateConstraint (q : MotionVariable ι → k) :
    (MatchingColumn B d → k) →ₗ[k] (MatchingRow d n → k) :=
  (matchingTargetEquiv d n).toLinearMap.comp
    ((actualJetSeamConstraint d n (fun i a => matrixMovedPoint q i (p i a)) r).comp
      (matchingSourceEquiv b d).toLinearMap)

variable [DecidableEq (MatchingColumn B d)]

def universalMotionMatchingMatrix :
    Matrix (MatchingRow d n) (MatchingColumn B d) (MotionRing k ι) :=
  Matrix.of fun a j =>
    let x := matchingSourceEquiv b d (Pi.single j 1)
    match a with
    | .inl ⟨i,h,e,l⟩ => universalMotionJetRow i (p i h) (d i+1) (x.2 i) e.val l
    | .inr ⟨i,l⟩ => MvPolynomial.C ((r i x.1-(show Layer k (d i) from x.2 i (Fin.last (d i)))) l)

variable [Fintype ι]

theorem actual_motion_matching_matrix_specialization (q : MotionVariable ι → k) :
    (universalMotionMatchingMatrix b d n p r).map (MvPolynomial.eval q) =
      (matchingCoordinateConstraint b d n p r q).toMatrix' := by
  ext a j
  rw [Matrix.map_apply,LinearMap.toMatrix'_apply]
  let x := matchingSourceEquiv b d (Pi.single j 1)
  cases a with
  | inl a =>
    rcases a with ⟨i,h,e,l⟩
    change MvPolynomial.eval q (universalMotionJetRow i (p i h) (d i+1) (x.2 i) e.val l) =
      atSites (n i) (fun h' => matrixMovedPoint q i (p i h')) (d i+1) (x.2 i) h e l
    exact actual_matrix_moved_atSites_polynomial_readback q i (n i) (p i) (d i+1) (x.2 i) h e l
  | inr a =>
    rcases a with ⟨i,l⟩
    change MvPolynomial.eval q (MvPolynomial.C ((r i x.1-(show Layer k (d i) from x.2 i (Fin.last (d i)))) l)) =
      (r i x.1-(show Layer k (d i) from x.2 i (Fin.last (d i)))) l
    exact MvPolynomial.eval_C _

omit [DecidableEq (MatchingColumn B d)] [Fintype ι] in
def actual_motion_matching_coordinate_kernel_equiv (q : MotionVariable ι → k) :
    ker (matchingCoordinateConstraint b d n p r q) ≃ₗ[k]
      ker (actualJetSeamConstraint d n (fun i a => matrixMovedPoint q i (p i a)) r) where
  toFun x := ⟨matchingSourceEquiv b d x.val,mem_ker.mpr (by
    apply (matchingTargetEquiv d n).injective
    change matchingCoordinateConstraint b d n p r q x.val = matchingTargetEquiv d n 0
    rw [map_zero]
    exact mem_ker.mp x.property)⟩
  invFun y := ⟨(matchingSourceEquiv b d).symm y.val,mem_ker.mpr (by
    change matchingTargetEquiv d n
      (actualJetSeamConstraint d n (fun i a => matrixMovedPoint q i (p i a)) r
        (matchingSourceEquiv b d ((matchingSourceEquiv b d).symm y.val))) = 0
    rw [LinearEquiv.apply_symm_apply,mem_ker.mp y.property,map_zero])⟩
  left_inv x := Subtype.ext ((matchingSourceEquiv b d).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((matchingSourceEquiv b d).apply_symm_apply y.val)
  map_add' x y := Subtype.ext ((matchingSourceEquiv b d).map_add x.val y.val)
  map_smul' c x := Subtype.ext ((matchingSourceEquiv b d).map_smul c x.val)

noncomputable def actual_motion_matching_matrix_kernel_equiv (q : MotionVariable ι → k) :
    ker ((universalMotionMatchingMatrix b d n p r).map (MvPolynomial.eval q)).mulVecLin ≃ₗ[k]
      multiSeam r (fun i => topJetTrace (n i) (fun a => matrixMovedPoint q i (p i a)) (d i)) := by
  rw [actual_motion_matching_matrix_specialization,LinearMap.mulVecLin_toMatrix']
  exact (actual_motion_matching_coordinate_kernel_equiv b d n p r q).trans
    (actual_jet_seam_constraint_kernel_equiv d n (fun i a => matrixMovedPoint q i (p i a)) r)

end
end BiranII.NativeMatrixMovedMatchingBlock
