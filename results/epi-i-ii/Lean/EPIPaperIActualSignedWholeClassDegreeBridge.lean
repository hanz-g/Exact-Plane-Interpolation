import EPIPaperIActualSignedMarkedLineInsertion
import EPIPaperICommonLatticeDegree

/-! The actual ordered signed line constructed with the original fixed
exceptional insertions and the actual A signed difference line represent
exactly the same marked Picard class. Use a native module isomorphism
between these two actual lines, and transport the specified insertion
itself, not an unrelated vector space of the same dimension. -/
namespace EPI.Incidence.Coble.RelativeExceptional
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase Hartogs
open EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
attribute [local instance] overClosed
variable {K : Type u} [Field K] {v : Ten → K × K}
variable (i : Function.Injective v)

theorem actual_signed_marked_whole_class (D : Div) (hD : 0 ≤ D.1) :
    mk (actualSignedMarkedLine (separate i) D) = mk (Lattice.whole i D) := by
  let d := separate i
  have hNeg : (D⁻).1 = 0 := by
    change max (-D.1) 0 = 0
    exact max_eq_right (neg_nonpos.mpr hD)
  have hPos : (D⁺).1 = D.1 := by
    have h := congrArg Prod.fst (Lattice.parts D)
    change (D⁺).1 - (D⁻).1 = D.1 at h
    rwa [hNeg,sub_zero] at h
  have hp : ((D⁺).1.toNat : ℤ) = D.1 := by
    rw [Int.toNat_of_nonneg (Lattice.positive D).1,hPos]
  have hn : ((D⁻).1.toNat : ℤ) = 0 := by
    rw [Int.toNat_of_nonneg (Lattice.negative D).1,hNeg]
  have hm (j : Ten) : (ordersOf D⁺ j : ℤ) - (ordersOf D⁻ j : ℤ) = D.2 j := by
    change (((D⁺).2 j).toNat : ℤ) - (((D⁻).2 j).toNat : ℤ) = D.2 j
    rw [Int.toNat_of_nonneg ((Lattice.positive D).2 j),
      Int.toNat_of_nonneg ((Lattice.negative D).2 j)]
    exact congrArg (fun A : Div => A.2 j) (Lattice.parts D)
  have hz : actualSignedMarkedClass d 0 (fun _ => 0) = 1 :=
    (actual_positive_marked_line_class d (0 : Div)).symm.trans
      ((Lattice.marked_class i 0).trans (Lattice.strict_zero i))
  have hBaseZero :
      LineBundleClass.pullback (down (coordinates v))
        (mk (bundle (EPIPaperI.CriticalProperRelativeTwistFrame.Twist K 0)
          (twist_frames K 0))) = 1 := by
    simpa only [actualSignedMarkedClass,zpow_zero,Finset.prod_const_one,mul_one] using hz
  have hProd :
      (∏ k : Ten, mk (actualFixedExceptionalBundle d k) ^ (ordersOf D⁺ k : ℤ)) *
      (∏ k : Ten, mk (actualFixedExceptionalBundle d k) ^ (ordersOf D⁻ k : ℤ))⁻¹ =
      ∏ k : Ten, mk (actualFixedExceptionalBundle d k) ^ D.2 k := by
    rw [← Finset.prod_inv_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    rw [← zpow_sub,hm]
  have hPlus : mk (markedLine d D⁺) =
      actualSignedMarkedClass d D.1 (fun j => (ordersOf D⁺ j : ℤ)) := by
    rw [actual_positive_marked_line_class,hp]
  have hMinus : mk (markedLine d D⁻) =
      actualSignedMarkedClass d 0 (fun j => (ordersOf D⁻ j : ℤ)) := by
    rw [actual_positive_marked_line_class,hn]
  calc
    mk (actualSignedMarkedLine d D) = actualSignedMarkedClass d D.1 D.2 :=
      actual_signed_marked_line_class d D hD
    _ = actualSignedMarkedClass d D.1 (fun j => (ordersOf D⁺ j : ℤ)) *
          (actualSignedMarkedClass d 0 (fun j => (ordersOf D⁻ j : ℤ)))⁻¹ := by
      unfold actualSignedMarkedClass
      rw [hBaseZero,one_mul,mul_assoc,hProd]
    _ = mk (Lattice.whole i D) := by
      change _ = mk ((markedLine d D⁺).tensorProduct (markedLine d D⁻).dual)
      rw [mk_tensorProduct,← inv_mk,hPlus,hMinus]

def actualSignedWholeModuleIso (D : Div) (hD : 0 ≤ D.1) :
    (actualSignedMarkedLine (separate i) D).obj ≅ (Lattice.whole i D).obj :=
  Classical.choice (mk_eq_mk_iff.mp (actual_signed_marked_whole_class i D hD))

def actualSignedWholeInsertion (D : Div) (hD : 0 ≤ D.1) :
    strict v D ⟶ (Lattice.whole i D).obj :=
  actualSignedMarkedLineInsertion (separate i) D ≫ (actualSignedWholeModuleIso i D hD).hom

theorem actual_signed_whole_insertion_readback (D : Div) (hD : 0 ≤ D.1) :
    actualSignedWholeInsertion i D hD ≫ (actualSignedWholeModuleIso i D hD).inv =
      actualSignedMarkedLineInsertion (separate i) D := by
  rw [actualSignedWholeInsertion,Category.assoc,Iso.hom_inv_id,Category.comp_id]

variable {A : Div}

theorem actual_signed_whole_curve_insertion_readback
    (C : Realized K (strict v A)) (D : Div) (hD : 0 ≤ D.1) :
    (Scheme.Modules.pullback C.ideal.subschemeι).map (actualSignedWholeInsertion i D hD) ≫
        ((Scheme.Modules.pullback C.ideal.subschemeι).mapIso
          (actualSignedWholeModuleIso i D hD)).inv =
      (Scheme.Modules.pullback C.ideal.subschemeι).map
        (actualSignedMarkedLineInsertion (separate i) D) := by
  let P := Scheme.Modules.pullback C.ideal.subschemeι
  change P.map (actualSignedWholeInsertion i D hD) ≫
    P.map (actualSignedWholeModuleIso i D hD).inv = _
  rw [← P.map_comp,actual_signed_whole_insertion_readback]

theorem actual_signed_marked_curve_degree
    (C : Realized K (strict v A)) [IsIntegral C.ideal.subscheme]
    (p : Nonnegative A) (D : Div) (hD : 0 ≤ D.1) :
    (onCurve C (actualSignedMarkedLine (separate i) D)).eulerDegree K = pair D A := by
  have h := congrArg (LineBundleClass.pullback C.ideal.subschemeι)
    (actual_signed_marked_whole_class i D hD)
  rw [LineBundleClass.pullback_mk,LineBundleClass.pullback_mk] at h
  have hd := congrArg (LineBundleClass.eulerDegree K) h
  rw [LineBundleClass.eulerDegree_mk,LineBundleClass.eulerDegree_mk] at hd
  exact hd.trans (Lattice.degree_whole i C p D)

end
end EPI.Incidence.Coble.RelativeExceptional
