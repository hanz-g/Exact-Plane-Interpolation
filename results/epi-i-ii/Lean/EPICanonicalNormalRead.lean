import EPIDirectionZero

/-! Use the actual pullback of cohomology to the original divisor.
A comparison for direct image is needed only to infer bijectivity,
so the argument is independent of its normalization. -/
namespace EPI.ActualNormalConnecting.Realized
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {Z : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k))]
  {L : Z.Modules} (C : Realized k L)

def pullActual (n : ℕ) :
    let _ := overClosed k C.ideal
    Cohomology L n →ₗ[k] Cohomology (restricted C.ideal L) n := by
  let _ := overClosed k C.ideal
  let _ : C.ideal.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  refine { __ := C.ideal.subschemeι.cohomologyPullback L n, map_smul' := ?_ }
  intro r z
  have hr : C.ideal.subschemeι.appTop (baseRingToGlobalSections k Z r) =
      baseRingToGlobalSections k C.ideal.subscheme r := by
    rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, HomIsOver.comp_over]
  change C.ideal.subschemeι.cohomologyPullback L n (r • z) =
    r • C.ideal.subschemeι.cohomologyPullback L n z
  rw [base_smul_cohomology,base_smul_cohomology,Scheme.Hom.cohomologyPullback_smul,hr]

theorem pull_unit_bijective (n : ℕ) :
    Function.Bijective (cohomologyMap (nativePushPullLineUnit C.ideal.subschemeι L) (n+1)) := by
  let _ := overClosed k C.ideal
  let _ : C.ideal.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let e := (C.ideal.subschemeι.cohomologyPushforwardBaseLinearEquiv k (restricted C.ideal L) (n+1)).trans
    (cohomologyBaseLinearEquivOfIso k C.iso (n+1))
  refine Eq.mp (congrArg Function.Bijective (funext ?_)) (e.symm.bijective.comp (C.compare n))
  intro x
  exact e.symm_apply_apply (cohomologyMap (nativePushPullLineUnit C.ideal.subschemeι L) (n+1) x)

theorem pull_actual_bijective (n : ℕ) : Function.Bijective (C.pullActual (n+1)) := by
  let g := C.ideal.subschemeι
  let e := Iso.refl ((pullback g).obj L)
  have b := restrict_bij g (𝟙 L) (nativePushPullLineUnit g L) (Category.id_comp _)
    e (𝟙 _) (by rw [(pullback g).map_id,Category.id_comp]; rfl) (n+1) (C.pull_unit_bijective n)
  let E := cohomologyAddEquivOfIso e (n+1)
  refine Eq.mp (congrArg Function.Bijective (funext ?_)) (E.symm.bijective.comp b)
  intro x
  exact E.symm_apply_apply (g.cohomologyPullback L (n+1) x)

def readActual :
    let _ := overClosed k C.ideal
    Cohomology L 1 ≃ₗ[k] C.group := by
  let _ := overClosed k C.ideal
  exact (LinearEquiv.ofBijective (C.pullActual 1) (C.pull_actual_bijective 0)).trans
    (cohomologyBaseLinearEquivOfIso k C.iso 1)

theorem readActual_apply (z : Cohomology L 1) :
    C.readActual z = cohomologyMap C.iso.hom 1 (C.ideal.subschemeι.cohomologyPullback L 1 z) :=
  rfl

end
end EPI.ActualNormalConnecting.Realized
