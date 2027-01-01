import EPIStrictInvertible
import EPISectionThroughIdeal
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import Mathlib.Data.List.FinRange

/-! Insert the actual fixed exceptional factors of a signed marked divisor.
Every step uses the ideal of the same marked exceptional component; no
unrelated line of the same numerical class is substituted. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.ActualNormalConnecting (bundle)
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open ProjectiveMarks BlowCenter
open EPIPaperI.CriticalProperRelativeTwistFrame
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {b : Ten → R × R}

def actualFixedExceptionalBundle (d : Separated (coordinates b)) (j : Ten) :
    InvertibleSheaf (Surface (coordinates b)) :=
  (ExceptionalWeight.one_component d j).isEffectiveCartier.toInvertibleSheaf

def actualSignedMarkedClass (d : Separated (coordinates b)) (n : ℤ) (m : Ten → ℤ) :
    LineBundleClass (Surface (coordinates b)) :=
  LineBundleClass.pullback (down (coordinates b)) (mk (bundle (Twist R n) (twist_frames R n))) *
    ∏ j, mk (actualFixedExceptionalBundle d j) ^ m j

theorem actual_positive_marked_line_class (d : Separated (coordinates b)) (a : Div) :
    mk (markedLine d a) =
      actualSignedMarkedClass d (a.1.toNat : ℤ) (fun j => (ordersOf a j : ℤ)) := by
  have hbase : mk (bundle ((Scheme.Modules.pullback (down (coordinates b))).obj (Twist R (a.1.toNat : ℤ)))
      (pulled_frames (coordinates b) (a.1.toNat : ℤ))) =
      LineBundleClass.pullback (down (coordinates b))
        (mk (bundle (Twist R (a.1.toNat : ℤ)) (twist_frames R (a.1.toNat : ℤ)))) := by
    exact (mk_eq_mk_iff.mpr ⟨Iso.refl _⟩).trans
      (LineBundleClass.pullback_mk (down (coordinates b))
        (bundle (Twist R (a.1.toNat : ℤ)) (twist_frames R (a.1.toNat : ℤ)))).symm
  have hprod :
      mk (ExceptionalWeight.cartier d (ordersOf a)).toInvertibleSheaf =
        ∏ j, mk (actualFixedExceptionalBundle d j) ^ ordersOf a j := by
    let hI : ∀ j ∈ (Finset.univ : Finset Ten),
        ((ExceptionalWeight.point (coordinates b) j) ^ ordersOf a j).IsEffectiveCartier :=
      fun j _ => TauCeti.isEffectiveCartier_pow
        (ExceptionalWeight.one_component d j).isEffectiveCartier (ordersOf a j)
    calc
      _ = ∏ j ∈ (Finset.univ : Finset Ten).attach, mk (hI j j.property).toInvertibleSheaf :=
        mk_toInvertibleSheaf_prod (Finset.univ : Finset Ten) hI
      _ = ∏ j, mk (actualFixedExceptionalBundle d j) ^ ordersOf a j := by
        change (∏ j ∈ (Finset.univ : Finset Ten).attach,
          mk (TauCeti.isEffectiveCartier_pow
            (ExceptionalWeight.one_component d (j : Ten)).isEffectiveCartier
            (ordersOf a j)).toInvertibleSheaf) = _
        calc
          _ = ∏ j ∈ (Finset.univ : Finset Ten).attach,
              mk (actualFixedExceptionalBundle d (j : Ten)) ^ ordersOf a j := by
            refine Finset.prod_congr rfl ?_
            intro j _
            exact mk_toInvertibleSheaf_pow
              (ExceptionalWeight.one_component d (j : Ten)).isEffectiveCartier (ordersOf a j)
          _ = _ := Finset.prod_attach _ (fun j =>
            mk (actualFixedExceptionalBundle d j) ^ ordersOf a j)
  unfold markedLine actualSignedMarkedClass
  rw [mk_tensorObj, hbase, hprod]; simp only [zpow_natCast]

def actualLowerMultiplicity (m : Ten → ℤ) (j : Ten) : Ten → ℤ :=
  fun k => m k + if k = j then -1 else 0

theorem actual_signed_marked_class_lower (d : Separated (coordinates b)) (n : ℤ)
    (m : Ten → ℤ) (j : Ten) :
    actualSignedMarkedClass d n (actualLowerMultiplicity m j) =
      actualSignedMarkedClass d n m * (mk (actualFixedExceptionalBundle d j))⁻¹ := by
  classical
  have h : (∏ k : Ten, mk (actualFixedExceptionalBundle d k) ^
      (if k = j then -1 else 0 : ℤ)) = (mk (actualFixedExceptionalBundle d j))⁻¹ := by
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro k _ hkj
      simp only [ite_eq_right hkj, zpow_zero]
  simp only [actualSignedMarkedClass, actualLowerMultiplicity, zpow_add, Finset.prod_mul_distrib,
    h, mul_assoc]

def actualAppendFixedLine (d : Separated (coordinates b))
    (L : InvertibleSheaf (Surface (coordinates b))) (j : Ten) :
    InvertibleSheaf (Surface (coordinates b)) :=
  InvertibleSheaf.tensorProduct L (actualFixedExceptionalBundle d j).dual

def actualFixedLineCancellation (d : Separated (coordinates b))
    (L : InvertibleSheaf (Surface (coordinates b))) (j : Ten) :
    (actualAppendFixedLine d L j).obj ⊗ (ExceptionalWeight.point (coordinates b) j).sheaf ≅
      L.obj := by
  let H := actualFixedExceptionalBundle d j
  exact (tensorRight H.obj).mapIso (InvertibleSheaf.tensorProductObjIso L H.dual) ≪≫
    (H.tensorRightDualEquivalence.unitIso.app L.obj).symm

def actualAppendFixedLineInsertion (d : Separated (coordinates b))
    (L : InvertibleSheaf (Surface (coordinates b))) (j : Ten) :
    L.obj ⟶ (actualAppendFixedLine d L j).obj :=
  (actualFixedLineCancellation d L j).inv ≫ includeIdeal
    (actualAppendFixedLine d L j).obj (ExceptionalWeight.point (coordinates b) j)

theorem actual_append_fixed_line_class (d : Separated (coordinates b))
    (L : InvertibleSheaf (Surface (coordinates b))) (j : Ten) (n : ℤ) (m : Ten → ℤ)
    (h : mk L = actualSignedMarkedClass d n m) :
    mk (actualAppendFixedLine d L j) = actualSignedMarkedClass d n (actualLowerMultiplicity m j) := by
  rw [actualAppendFixedLine, mk_tensorProduct, ← inv_mk, h, actual_signed_marked_class_lower]

def actualFixedLineList (d : Separated (coordinates b)) :
    List Ten → InvertibleSheaf (Surface (coordinates b)) → InvertibleSheaf (Surface (coordinates b))
  | [], L => L
  | j :: l, L => actualFixedLineList d l (actualAppendFixedLine d L j)

def actualFixedLineListInsertion (d : Separated (coordinates b)) :
    (l : List Ten) → (L : InvertibleSheaf (Surface (coordinates b))) →
      L.obj ⟶ (actualFixedLineList d l L).obj
  | [], L => 𝟙 L.obj
  | j :: l, L => actualAppendFixedLineInsertion d L j ≫
      actualFixedLineListInsertion d l (actualAppendFixedLine d L j)

theorem actual_fixed_line_list_class (d : Separated (coordinates b)) (l : List Ten)
    (L : InvertibleSheaf (Surface (coordinates b))) (n : ℤ) (m : Ten → ℤ)
    (h : mk L = actualSignedMarkedClass d n m) :
    mk (actualFixedLineList d l L) =
      actualSignedMarkedClass d n (fun j => m j - (l.count j : ℤ)) := by
  induction l generalizing L m with
  | nil => simpa only [actualFixedLineList, List.count_nil, Nat.cast_zero, sub_zero] using h
  | cons i l ih =>
    rw [actualFixedLineList, ih (actualAppendFixedLine d L i) (actualLowerMultiplicity m i)
      (actual_append_fixed_line_class d L i n m h)]
    apply congrArg (actualSignedMarkedClass d n)
    funext j
    by_cases hij : i = j
    · subst i
      simp only [actualLowerMultiplicity, ↓reduceIte, List.count_cons_self, Nat.cast_add, Nat.cast_one]
      omega
    · have hji : j ≠ i := Ne.symm hij
      simp only [actualLowerMultiplicity, ite_eq_right hji, List.count_cons_of_ne hij, add_zero]

def actualNegativeRoster (a : Div) : List Ten :=
  (List.finRange 10).flatMap (fun j => List.replicate ((-a.2 j).toNat) j)

private theorem count_flat_replicate (l : List Ten) (f : Ten → ℕ) (j : Ten) :
    (l.flatMap (fun i => List.replicate (f i) i)).count j = l.count j * f j := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases hij : i = j
    · subst i
      rw [List.flatMap_cons, List.count_append, List.count_replicate_self,
        ih, List.count_cons_self, Nat.add_mul, Nat.one_mul]
      exact Nat.add_comm _ _
    · have hb : (i == j) = false := beq_false_of_ne hij
      simp only [List.flatMap_cons, List.count_append, List.count_replicate, hb, Bool.false_eq_true,
        ↓reduceIte, ih, List.count_cons_of_ne hij, Nat.zero_add]

theorem actual_negative_roster_count (a : Div) (j : Ten) :
    (actualNegativeRoster a).count j = (-a.2 j).toNat := by
  rw [actualNegativeRoster, count_flat_replicate, List.count_finRange, one_mul]

def actualSignedMarkedLine (d : Separated (coordinates b)) (a : Div) :
    InvertibleSheaf (Surface (coordinates b)) :=
  actualFixedLineList d (actualNegativeRoster a) (markedLine d a)

def actualSignedMarkedLineInsertion (d : Separated (coordinates b)) (a : Div) :
    strict b a ⟶ (actualSignedMarkedLine d a).obj :=
  actualFixedLineListInsertion d (actualNegativeRoster a) (markedLine d a)

theorem actual_signed_marked_line_class (d : Separated (coordinates b)) (a : Div)
    (ha : 0 ≤ a.1) :
    mk (actualSignedMarkedLine d a) = actualSignedMarkedClass d a.1 a.2 := by
  rw [actualSignedMarkedLine, actual_fixed_line_list_class d (actualNegativeRoster a)
    (markedLine d a) (a.1.toNat : ℤ) _ (actual_positive_marked_line_class d a)]
  rw [Int.toNat_of_nonneg ha]
  apply congrArg (actualSignedMarkedClass d a.1)
  funext j
  rw [actual_negative_roster_count]
  change ((a.2 j).toNat : ℤ) - ((-a.2 j).toNat : ℤ) = a.2 j
  omega

theorem actual_negative_roster_only_negative (a : Div) {j : Ten}
    (hj : j ∈ actualNegativeRoster a) : (ordersOf a j : ℤ) = 0 := by
  have h := List.count_pos_iff.mpr hj
  rw [actual_negative_roster_count] at h
  change ((a.2 j).toNat : ℤ) = 0
  omega

end
end EPI.Incidence.Coble.Hartogs
