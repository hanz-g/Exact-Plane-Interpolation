import EPIPaperIActualSignedMarkedLineInsertion
import EPIPaperIActualRelativeMarkedSignedFixedExceptionalStep
import EPIPaperIOrdinarySections

/-! The signed marked line admits the original positive plane-section
space, by canonical insertion of fixed exceptional components. The map is
a bijection on actual global sections, including over a nonreduced base. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.ActualNormalConnecting (bundle)
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open ProjectiveMarks BlowCenter RelativeExceptional
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open BlowBase
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {b : Ten → R × R}

theorem actual_signed_marked_class_relative (d : Separated (coordinates b)) (n : ℤ)
    (m : Ten → ℤ) :
    actualSignedMarkedClass d n m =
      LineBundleClass.pullback (down (coordinates b))
        (mk (originalRelativeMarkedPlaneTwist R n)) *
      ∏ k, mk (ExceptionalWeight.one_component d k).isEffectiveCartier.toInvertibleSheaf ^ m k := by
  have h : mk (bundle (Twist R n) (twist_frames R n)) =
      mk (originalRelativeMarkedPlaneTwist R n) :=
    mk_eq_mk_iff.mpr ⟨Iso.refl _⟩
  unfold actualSignedMarkedClass actualFixedExceptionalBundle
  rw [h]

theorem actual_append_fixed_line_insertion_bijective (d : Separated (coordinates b))
    (L : InvertibleSheaf (Surface (coordinates b))) (j : Ten) (n : ℤ) (m : Ten → ℤ)
    (h : mk L = actualSignedMarkedClass d n m) (hj : m j ≤ 0) :
    Function.Bijective ((actualAppendFixedLineInsertion d L j).app ⊤) := by
  have hClass := (actual_append_fixed_line_class d L j n m h).trans
    (actual_signed_marked_class_relative d n (actualLowerMultiplicity m j))
  have hn : actualLowerMultiplicity m j j < 0 := by
    simp only [actualLowerMultiplicity, ↓reduceIte]
    omega
  have hStep := actual_relative_marked_signed_fixed_exceptional_step d (chooseAll d j)
    (actualAppendFixedLine d L j) n (actualLowerMultiplicity m j) hClass hn
  rw [actualAppendFixedLineInsertion, Scheme.Modules.Hom.comp_app]
  exact hStep.comp (ConcreteCategory.bijective_of_isIso ((actualFixedLineCancellation d L j).inv.app ⊤))

theorem actual_fixed_line_list_insertion_bijective (d : Separated (coordinates b)) (l : List Ten)
    (L : InvertibleSheaf (Surface (coordinates b))) (n : ℤ) (m : Ten → ℤ)
    (h : mk L = actualSignedMarkedClass d n m) (hm : ∀ j ∈ l, m j ≤ 0) :
    Function.Bijective ((actualFixedLineListInsertion d l L).app ⊤) := by
  induction l generalizing L m with
  | nil =>
    change Function.Bijective (Scheme.Modules.Hom.app (𝟙 L.obj) ⊤)
    exact ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app (𝟙 L.obj) ⊤)
  | cons i l ih =>
    have hi : m i ≤ 0 := hm i (List.mem_cons_self)
    have ht : ∀ j ∈ l, actualLowerMultiplicity m i j ≤ 0 := by
      intro j hj
      have h0 := hm j (List.mem_cons_of_mem i hj)
      by_cases hij : j = i
      · simp only [actualLowerMultiplicity, ite_eq_left hij]
        omega
      · simpa only [actualLowerMultiplicity, ite_eq_right hij, add_zero] using h0
    let L' := actualAppendFixedLine d L i
    let Q := actualFixedLineList d l L'
    let f : L.obj ⟶ L'.obj := actualAppendFixedLineInsertion d L i
    let g : L'.obj ⟶ Q.obj := actualFixedLineListInsertion d l L'
    change Function.Bijective (Scheme.Modules.Hom.app (f ≫ g) ⊤)
    rw [Scheme.Modules.Hom.comp_app]
    exact (ih (actualAppendFixedLine d L i) (actualLowerMultiplicity m i)
      (actual_append_fixed_line_class d L i n m h) ht).comp
        (actual_append_fixed_line_insertion_bijective d L i n m h hi)

theorem actual_signed_marked_line_insertion_bijective (d : Separated (coordinates b)) (a : Div) :
    Function.Bijective ((actualSignedMarkedLineInsertion d a).app ⊤) := by
  exact actual_fixed_line_list_insertion_bijective d (actualNegativeRoster a)
    (markedLine d a) (a.1.toNat : ℤ) (fun j => (ordersOf a j : ℤ))
    (actual_positive_marked_line_class d a)
    (fun j hj => le_of_eq (actual_negative_roster_only_negative a hj))

attribute [local instance] Hartogs.over

def actualSignedMarkedInsertionLinear (d : Separated (coordinates b)) (a : Div) :
    Γ(strict b a,⊤) →ₗ[R] Γ((actualSignedMarkedLine d a).obj,⊤) where
  toFun := (actualSignedMarkedLineInsertion d a).app ⊤
  map_add' := map_add ((actualSignedMarkedLineInsertion d a).app ⊤).hom
  map_smul' := fun c z =>
    (actualSignedMarkedLineInsertion d a).app_smul (scalar _ (BlowCenter.family (coordinates b)) c) z

def actualSignedMarkedInsertionEquiv (d : Separated (coordinates b)) (a : Div) :
    Γ(strict b a,⊤) ≃ₗ[R] Γ((actualSignedMarkedLine d a).obj,⊤) :=
  LinearEquiv.ofBijective (actualSignedMarkedInsertionLinear d a)
    (actual_signed_marked_line_insertion_bijective d a)

variable {K : Type u} [Field K] {v : Ten → K × K}

def actualSignedMarkedPlaneEquiv (e : Function.Injective v) (a : Div) :
    Γ((actualSignedMarkedLine (separate e) a).obj,⊤) ≃ₗ[K] sections v a :=
  (actualSignedMarkedInsertionEquiv (separate e) a).symm.trans (planeEquiv e a)

theorem actual_signed_marked_plane_equiv_on_insertion (e : Function.Injective v) (a : Div)
    (s : Γ(strict v a,⊤)) :
    actualSignedMarkedPlaneEquiv e a ((actualSignedMarkedLineInsertion (separate e) a).app ⊤ s) =
      planeEquiv e a s := by
  change planeEquiv e a ((actualSignedMarkedInsertionEquiv (separate e) a).symm
    (actualSignedMarkedInsertionEquiv (separate e) a s)) = planeEquiv e a s
  rw [LinearEquiv.symm_apply_apply]

theorem actual_signed_marked_plane_equiv_readback (e : Function.Injective v) (a : Div)
    (s : Γ((actualSignedMarkedLine (separate e) a).obj,⊤)) (F : planeGrading K a.1.toNat) :
    (actualSignedMarkedPlaneEquiv e a s).val = value F ↔
      (forget v a).app ⊤ ((actualSignedMarkedInsertionEquiv (separate e) a).symm s) =
        raised (coordinates v) F :=
  planeEquiv_eq e a _ F

end
end EPI.Incidence.Coble.Hartogs
