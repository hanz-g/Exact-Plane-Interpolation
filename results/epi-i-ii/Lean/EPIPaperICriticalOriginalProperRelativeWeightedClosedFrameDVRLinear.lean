import EPIPaperICriticalOriginalProperRelativeActualWeightedNativeH0
import EPIPaperICriticalOriginalProjectiveNativeHomogeneousPullbackScalar

/-! Canonical native scalar action in the evaluation square: the actual
closed-frame map and the actual global adjunction unit are DVR-linear. -/
namespace EPIPaperI.CriticalOriginalProperRelativeWeightedClosedFrameDVRLinear
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPIPaperI.CriticalOriginalProperRelativeActualWeightedNativeH0
open EPIPaperI.CriticalOriginalProjectiveNativeHomogeneousPullbackScalar
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev actualNativeClosedWeightedTwistTarget (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) :=
  let π := originalRelativeTwoOpenProjection p hp
  let i := (actualWeightedOnProperRelative p hp n).subschemeι
  let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
  (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)

abbrev actualNativeClosedWeightedTopCoefficient (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    Base k →+* Γ((actualWeightedOnProperRelative p hp n).subscheme, ⊤) :=
  let i := (actualWeightedOnProperRelative p hp n).subschemeι
  (i.appLE ⊤ ⊤ (Scheme.Hom.preimage_top i).ge).hom.comp
    (originalNativeProjectiveTopCoefficient (originalRelativeTwoOpenProjection p hp))

def actualWeightedClosedGlobalFrameDVRLinearEquiv (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) :
    let π := originalRelativeTwoOpenProjection p hp
    let Z := (actualWeightedOnProperRelative p hp n).subscheme
    let Q := actualNativeClosedWeightedTwistTarget p hp n D
    letI : Module (Base k) Γ(Q, ⊤) := Module.compHom Γ(Q, ⊤) (originalNativeProjectiveTopCoefficient π)
    letI : Module (Base k) Γ(Z, ⊤) := Module.compHom Γ(Z, ⊤) (actualNativeClosedWeightedTopCoefficient p hp n)
    Γ(Q, ⊤) ≃ₗ[Base k] Γ(Z, ⊤) := by
  let Y := originalRelativeTwoOpenGlued p hp
  let π := originalRelativeTwoOpenProjection p hp
  let J := actualWeightedOnProperRelative p hp n
  let Z := J.subscheme
  let i := J.subschemeι
  let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
  let P := (Scheme.Modules.pullback i).obj M
  let Q := actualNativeClosedWeightedTwistTarget p hp n D
  let N := nativeUnit Z
  let θ := originalNativeProjectiveTopCoefficient π
  let θZ := actualNativeClosedWeightedTopCoefficient p hp n
  letI : Module (Base k) Γ(Q, ⊤) := Module.compHom Γ(Q, ⊤) θ
  letI : Module (Base k) Γ(Z, ⊤) := Module.compHom Γ(Z, ⊤) θZ
  change Γ(Q, ⊤) ≃ₗ[Base k] Γ(Z, ⊤)
  let V : Z.Opens := i ⁻¹ᵁ (⊤ : Y.Opens)
  let r : (⊤ : Z.Opens) ⟶ V := homOfLE (Scheme.Hom.preimage_top i).ge
  let F : P ≅ N := actual_proper_closed_twist_frame p hp n D
  let a : Γ(P, V) ⟶ Γ(N, V) := F.hom.app V
  let b : Γ(N, V) ⟶ Γ(N, (⊤ : Z.Opens)) := N.presheaf.map r.op
  let e : Γ(Q, ⊤) →+ Γ(Z, ⊤) := b.hom.comp a.hom
  let _ : IsIso a := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp (Iso.isIso_hom F)) V
  have hr : r = eqToHom (Scheme.Hom.preimage_top i).symm := Subsingleton.elim _ _
  let _ : IsIso b := by
    change IsIso (N.presheaf.map r.op)
    rw [hr, eqToHom_op]
    exact Functor.map_isIso _ _
  have he : Function.Bijective e :=
    (ConcreteCategory.bijective_of_isIso b).comp (ConcreteCategory.bijective_of_isIso a)
  exact
    { toEquiv := Equiv.ofBijective e he
      map_add' := map_add e
      map_smul' := fun c t => by
        let z : Γ(Z, V) := (i.app (⊤ : Y.Opens)).hom (θ c)
        let t' : Γ(P, V) := t
        change b.hom (a.hom (z • t')) = θZ c • b.hom (a.hom t')
        have ha : a.hom (z • t') = z • a.hom t' :=
          Scheme.Modules.Hom.app_smul F.hom z t'
        exact (congrArg b.hom ha).trans (N.map_smul r z (a.hom t')) }

theorem actualWeightedClosedGlobalFrameDVRLinearEquiv_apply (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ)
    (s : Γ(actualNativeClosedWeightedTwistTarget p hp n D, ⊤)) :
    let Z := (actualWeightedOnProperRelative p hp n).subscheme
    let i := (actualWeightedOnProperRelative p hp n).subschemeι
    let V := i ⁻¹ᵁ (⊤ : (originalRelativeTwoOpenGlued p hp).Opens)
    let r : (⊤ : Z.Opens) ⟶ V := homOfLE (Scheme.Hom.preimage_top i).ge
    actualWeightedClosedGlobalFrameDVRLinearEquiv p hp n D s =
      ((nativeUnit Z).presheaf.map r.op).hom
        (((actual_proper_closed_twist_frame p hp n D).hom.app V).hom s) := rfl

def actualWeightedNativeTopUnitDVRLinear (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) :
    let π := originalRelativeTwoOpenProjection p hp
    let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
    let Q := actualNativeClosedWeightedTwistTarget p hp n D
    letI : Module (Base k) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (originalNativeProjectiveTopCoefficient π)
    letI : Module (Base k) Γ(Q, ⊤) := Module.compHom Γ(Q, ⊤) (originalNativeProjectiveTopCoefficient π)
    Γ(M, ⊤) →ₗ[Base k] Γ(Q, ⊤) := by
  let π := originalRelativeTwoOpenProjection p hp
  let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
  let Q := actualNativeClosedWeightedTwistTarget p hp n D
  let θ := originalNativeProjectiveTopCoefficient π
  letI : Module (Base k) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) θ
  letI : Module (Base k) Γ(Q, ⊤) := Module.compHom Γ(Q, ⊤) θ
  change Γ(M, ⊤) →ₗ[Base k] Γ(Q, ⊤)
  let q := actualWeightedNativeTopUnit p hp n D
  exact
    { toFun := (q.app ⊤).hom
      map_add' := map_add (q.app ⊤).hom
      map_smul' := fun c s => Scheme.Modules.Hom.app_smul q (θ c) s }

theorem actualWeightedNativeTopUnitDVRLinear_apply (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ)
    (s : Γ((Scheme.Modules.pullback (originalRelativeTwoOpenProjection p hp)).obj
      (Twist (Base k) (D : ℤ)), ⊤)) :
    actualWeightedNativeTopUnitDVRLinear p hp n D s =
      ((actualWeightedNativeTopUnit p hp n D).app ⊤).hom s := rfl

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedClosedFrameDVRLinear
