import BiranIINativeClosedLineDiagram
import BiranIIClosedSubschemeAffineSectionEqualizer

/-! Actual affine framed restriction on the closed pieces, independent
of the chosen lifts of their coefficients. This uses the native module
line, its original adjunction, and the actual closed inclusion appLE. -/
namespace BiranII.NativeClosedLineFramedRestriction
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.ClosedSubschemeAffineSectionEqualizer
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_closed_structural_app_comp_restriction
    {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (U : X.affineOpens) :
    I.subschemeι.app U.val ≫ closedNativeRestriction h U = J.subschemeι.app U.val := by
  let i : I.subscheme ⟶ X := I.subschemeι
  let j : J.subscheme ⟶ X := J.subschemeι
  let f : J.subscheme ⟶ I.subscheme := Scheme.IdealSheafData.inclusion h
  let V := j ⁻¹ᵁ U.val
  have hEq : f ≫ i = j := Scheme.IdealSheafData.inclusion_subschemeι h
  have hp : V ≤ f ⁻¹ᵁ i ⁻¹ᵁ U.val := le_of_eq
    ((congrArg (fun g : J.subscheme ⟶ X => g ⁻¹ᵁ U.val) hEq).symm)
  have hCongr (g g' : J.subscheme ⟶ X) (e : g = g')
      (hg : V ≤ g ⁻¹ᵁ U.val) (hg' : V ≤ g' ⁻¹ᵁ U.val) :
      g.appLE U.val V hg = g'.appLE U.val V hg' := by
    subst g'
    rfl
  change i.app U.val ≫ f.appLE (i ⁻¹ᵁ U.val) V hp = j.app U.val
  exact (Scheme.Hom.comp_appLE f i U.val V hp).symm.trans
    ((hCongr _ _ hEq hp le_rfl).trans (Scheme.Hom.appLE_eq_app j))

def actualClosedLineFramedValue {X : Scheme.{u}} (I : X.IdealSheafData)
    (M : X.Modules) (U : X.affineOpens) (s : Γ(M,U.val)) :
    ClosedSections I U → Γ(nativePushPullLine I.subschemeι M,U.val) :=
  fun a => by
    let z : Γ((pullback I.subschemeι).obj M, I.subschemeι ⁻¹ᵁ U.val) :=
      (nativePushPullLineUnit I.subschemeι M).app U.val s
    exact a • z

theorem actual_closed_line_framed_value_restrict
    {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (M : X.Modules)
    (U : X.affineOpens) (s : Γ(M,U.val)) (a : ClosedSections I U) :
    (actualClosedLineRestriction h M).app U.val (actualClosedLineFramedValue I M U s a) =
      actualClosedLineFramedValue J M U s (closedNativeRestriction h U a) := by
  obtain ⟨b,hb⟩ := I.subschemeι_app_surjective U a
  let qI := nativePushPullLineUnit I.subschemeι M
  let qJ := nativePushPullLineUnit J.subschemeι M
  let r := actualClosedLineRestriction h M
  have hUnit : r.app U.val (qI.app U.val s) = qJ.app U.val s :=
    congrArg (fun g : M ⟶ nativePushPullLine J.subschemeι M => g.app U.val s)
      (actualClosedLineRestriction_unit h M)
  have hA : closedNativeRestriction h U a = (J.subschemeι.app U.val) b :=
    (congrArg (fun x : ClosedSections I U => closedNativeRestriction h U x) hb.symm).trans
      (ConcreteCategory.congr_hom (actual_closed_structural_app_comp_restriction h U) b)
  have hSrc : actualClosedLineFramedValue I M U s a = b • qI.app U.val s := by
    rw [← hb]
    rfl
  have hTgt : actualClosedLineFramedValue J M U s (closedNativeRestriction h U a) =
      b • qJ.app U.val s := by
    rw [hA]
    rfl
  change r.app U.val (actualClosedLineFramedValue I M U s a) = _
  rw [hSrc, hTgt]
  exact (Scheme.Modules.Hom.app_smul r b (qI.app U.val s)).trans
    (congrArg (fun z : Γ(nativePushPullLine J.subschemeι M,U.val) => b • z) hUnit)

end
end BiranII.NativeClosedLineFramedRestriction
