import EPIPaperICriticalOriginalProperRelativeWeightedHomogeneousNativeUnitTop

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
namespace EPIPaperI.CriticalOriginalRelativeWeightedClosedTopFrameNaturality
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
open EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitTop

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra
theorem actual_closed_frame_unit_top_eq_X0_restriction (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ)
    (s : Γ((Scheme.Modules.pullback (originalRelativeTwoOpenProjection p hp)).obj
      (Twist (Base k) (D : ℤ)), ⊤)) :
    let Y := originalRelativeTwoOpenGlued p hp
    let π := originalRelativeTwoOpenProjection p hp
    let J := actualWeightedOnProperRelative p hp n
    let i := J.subschemeι
    let Z := J.subscheme
    let N := nativeUnit Z
    let W : Y.Opens := π ⁻¹ᵁ XZeroOpen (Base k)
    let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
    let η := (pullbackPushforwardAdjunction i).unit.app M
    let F := (actual_proper_closed_twist_frame p hp n D).hom
    let A : Z.Opens := i ⁻¹ᵁ W
    let B : Z.Opens := i ⁻¹ᵁ (⊤ : Y.Opens)
    let rA : (⊤ : Z.Opens) ⟶ A :=
      homOfLE (original_proper_full_DVR_weighted_closed_preimage_X0_top p hp n).ge
    let rB : (⊤ : Z.Opens) ⟶ B := homOfLE (Scheme.Hom.preimage_top i).ge
    let v : W ⟶ (⊤ : Y.Opens) := homOfLE le_top
    (N.presheaf.map rB.op).hom ((F.app B).hom ((η.app ⊤).hom s)) =
      (N.presheaf.map rA.op).hom ((F.app A).hom ((η.app W).hom ((M.presheaf.map v.op).hom s))) := by
  let Y := originalRelativeTwoOpenGlued p hp
  let π := originalRelativeTwoOpenProjection p hp
  let J := actualWeightedOnProperRelative p hp n
  let i := J.subschemeι
  let Z := J.subscheme
  let N := nativeUnit Z
  let W : Y.Opens := π ⁻¹ᵁ XZeroOpen (Base k)
  let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
  let P := (Scheme.Modules.pullback i).obj M
  let η := (pullbackPushforwardAdjunction i).unit.app M
  let F := (actual_proper_closed_twist_frame p hp n D).hom
  let A : Z.Opens := i ⁻¹ᵁ W
  let B : Z.Opens := i ⁻¹ᵁ (⊤ : Y.Opens)
  let v : W ⟶ (⊤ : Y.Opens) := homOfLE le_top
  let rA : (⊤ : Z.Opens) ⟶ A :=
    homOfLE (original_proper_full_DVR_weighted_closed_preimage_X0_top p hp n).ge
  let rB : (⊤ : Z.Opens) ⟶ B := homOfLE (Scheme.Hom.preimage_top i).ge
  let vAB : A ⟶ B := (TopologicalSpace.Opens.map i.base).map v
  let a := (η.app ⊤).hom s
  let b := (η.app W).hom ((M.presheaf.map v.op).hom s)
  have hq_hom : M.presheaf.map v.op ≫ η.app W =
      η.app ⊤ ≫ P.presheaf.map vAB.op :=
    η.mapPresheaf.naturality v.op
  have hq : b = (P.presheaf.map vAB.op).hom a :=
    congrArg (fun f : Γ(M, (⊤ : Y.Opens)) ⟶ Γ(P, A) => f.hom s) hq_hom
  have hnat : (P.presheaf.map vAB.op) ≫ F.app A = F.app B ≫ N.presheaf.map vAB.op :=
    F.mapPresheaf.naturality vAB.op
  have hb : (F.app A).hom b = (N.presheaf.map vAB.op).hom ((F.app B).hom a) :=
    (congrArg (F.app A).hom hq).trans (ConcreteCategory.congr_hom hnat a)
  have hv : rA ≫ vAB = rB := Subsingleton.elim _ _
  have hr : N.presheaf.map vAB.op ≫ N.presheaf.map rA.op = N.presheaf.map rB.op := by
    rw [← Functor.map_comp, ← op_comp, hv]
  exact (ConcreteCategory.congr_hom hr ((F.app B).hom a)).symm.trans
    (congrArg (N.presheaf.map rA.op).hom hb.symm)

end
end EPIPaperI.CriticalOriginalRelativeWeightedClosedTopFrameNaturality
