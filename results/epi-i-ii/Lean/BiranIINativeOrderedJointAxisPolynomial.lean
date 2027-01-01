import BiranIINativeFiniteOrderedParameterRing
import Mathlib.Algebra.MvPolynomial.Rename

/-! The actual ordered parameter ring of labeled affine planes is the literal polynomial ring on
the same two variable axes for every ordered label. The isomorphism retains the original native
coproduct inclusions and has exact generator readback in both directions. -/
namespace BiranII.NativeOrderedJointAxisPolynomial
open BiranII.NativeFiniteOrderedParameterRing
open MvPolynomial
set_option autoImplicit false
noncomputable section
universe u

abbrev orderedAxisPolynomialFamily (k : Type u) [CommRing k] (n : ℕ) :
    Fin n → CommAlgCat.{u} k := fun _ => CommAlgCat.of k (MvPolynomial (Fin 2) k)

abbrev OrderedJointAxis (n : ℕ) := ULift.{u} (Fin n) × Fin 2

private def jointAxisForward (k : Type u) [CommRing k] (n : ℕ) :
    orderedParameterRing (orderedAxisPolynomialFamily k n) →ₐ[k]
      MvPolynomial (OrderedJointAxis.{u} n) k :=
  orderedParameterPoint (orderedAxisPolynomialFamily k n)
    (fun i => MvPolynomial.rename (fun j : Fin 2 => (⟨i⟩,j)))

private def jointAxisBackward (k : Type u) [CommRing k] (n : ℕ) :
    MvPolynomial (OrderedJointAxis.{u} n) k →ₐ[k]
      orderedParameterRing (orderedAxisPolynomialFamily k n) :=
  MvPolynomial.aeval (fun a : OrderedJointAxis.{u} n =>
    orderedParameterInclusion (orderedAxisPolynomialFamily k n) a.1.down (MvPolynomial.X a.2))

private theorem jointAxisForward_X (k : Type u) [CommRing k] (n : ℕ) (i : Fin n) (j : Fin 2) :
    jointAxisForward k n
      (orderedParameterInclusion (orderedAxisPolynomialFamily k n) i (MvPolynomial.X j)) =
      MvPolynomial.X ((⟨i⟩ : ULift.{u} (Fin n)),j) := by
  let B := orderedAxisPolynomialFamily k n
  let r (i : Fin n) : B i →ₐ[k] MvPolynomial (OrderedJointAxis.{u} n) k :=
    MvPolynomial.rename (fun j : Fin 2 => (⟨i⟩,j))
  exact (orderedParameterPoint_inclusion B r i (MvPolynomial.X j)).trans
    (MvPolynomial.rename_X _ _)

private theorem jointAxisBackward_X (k : Type u) [CommRing k] (n : ℕ) (i : Fin n) (j : Fin 2) :
    jointAxisBackward k n (MvPolynomial.X ((⟨i⟩ : ULift.{u} (Fin n)),j)) =
      orderedParameterInclusion (orderedAxisPolynomialFamily k n) i (MvPolynomial.X j) :=
  MvPolynomial.aeval_X
    (fun a : OrderedJointAxis.{u} n =>
      orderedParameterInclusion (orderedAxisPolynomialFamily k n) a.1.down (MvPolynomial.X a.2))
    ((⟨i⟩ : ULift.{u} (Fin n)),j)

private theorem jointAxisForward_comp_backward (k : Type u) [CommRing k] (n : ℕ) :
    (jointAxisForward k n).comp (jointAxisBackward k n) =
      AlgHom.id k (MvPolynomial (OrderedJointAxis.{u} n) k) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨⟨i⟩,j⟩
  change jointAxisForward k n (jointAxisBackward k n (MvPolynomial.X (⟨i⟩,j))) =
    MvPolynomial.X (⟨i⟩,j)
  rw [jointAxisBackward_X,jointAxisForward_X]

private theorem jointAxisBackward_comp_forward (k : Type u) [CommRing k] (n : ℕ) :
    (jointAxisBackward k n).comp (jointAxisForward k n) =
      AlgHom.id k (orderedParameterRing (orderedAxisPolynomialFamily k n)) := by
  let B := orderedAxisPolynomialFamily k n
  let F := (jointAxisBackward k n).comp (jointAxisForward k n)
  have hIncl (i : Fin n) : F.comp (orderedParameterInclusion B i) =
      orderedParameterInclusion B i := by
    apply MvPolynomial.algHom_ext
    intro j
    change jointAxisBackward k n (jointAxisForward k n
      (orderedParameterInclusion B i (MvPolynomial.X j))) = _
    rw [jointAxisForward_X,jointAxisBackward_X]
  have hgf₁ : F = orderedParameterPoint B (orderedParameterInclusion B) :=
    orderedParameterPoint_unique B (orderedParameterInclusion B) F
      (fun i x => congrArg (fun h : B i →ₐ[k] orderedParameterRing B => h x) (hIncl i))
  have hgf₂ : AlgHom.id k (orderedParameterRing B) = orderedParameterPoint B (orderedParameterInclusion B) :=
    orderedParameterPoint_unique B (orderedParameterInclusion B) (AlgHom.id k (orderedParameterRing B))
      (fun _ _ => rfl)
  exact hgf₁.trans hgf₂.symm

def nativeOrderedJointAxisEquiv (k : Type u) [CommRing k] (n : ℕ) :
    orderedParameterRing (orderedAxisPolynomialFamily k n) ≃ₐ[k]
      MvPolynomial (OrderedJointAxis.{u} n) k :=
  AlgEquiv.ofAlgHom (jointAxisForward k n) (jointAxisBackward k n)
    (jointAxisForward_comp_backward k n) (jointAxisBackward_comp_forward k n)

theorem actual_native_ordered_joint_axis_equiv_X
    (k : Type u) [CommRing k] (n : ℕ) (i : Fin n) (j : Fin 2) :
    nativeOrderedJointAxisEquiv k n
      (orderedParameterInclusion (orderedAxisPolynomialFamily k n) i (MvPolynomial.X j)) =
      MvPolynomial.X ((⟨i⟩ : ULift.{u} (Fin n)),j) := by
  rw [nativeOrderedJointAxisEquiv,AlgEquiv.ofAlgHom_apply]
  exact jointAxisForward_X k n i j

theorem actual_native_ordered_joint_axis_equiv_symm_X
    (k : Type u) [CommRing k] (n : ℕ) (i : Fin n) (j : Fin 2) :
    (nativeOrderedJointAxisEquiv k n).symm
      (MvPolynomial.X ((⟨i⟩ : ULift.{u} (Fin n)),j)) =
      orderedParameterInclusion (orderedAxisPolynomialFamily k n) i (MvPolynomial.X j) := by
  rw [nativeOrderedJointAxisEquiv,AlgEquiv.ofAlgHom_symm_apply]
  exact jointAxisBackward_X k n i j

end
end BiranII.NativeOrderedJointAxisPolynomial
