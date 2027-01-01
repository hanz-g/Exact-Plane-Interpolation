import EPIPaperICobleWeightedAssociatedGradedSpanning

namespace EPIPaperI.CobleWeightedActualCoefficientClasses
open EPIPaperI.CobleWeightedCartierLift
open EPIPaperI.CobleWeightedAssociatedGradedIndependence
open EPIPaperI.CobleWeightedAssociatedGradedSpanning
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

abbrev pairIdeal (U V : R) : Ideal R := Ideal.span ({U} : Set R) ⊔ Ideal.span ({V} : Set R)

private theorem homogeneousWeightLift_sub (U V : R) (l : ℕ) (a b : ℕ → R) :
    homogeneousWeightLift U V l (fun j => a j - b j) =
      homogeneousWeightLift U V l a - homogeneousWeightLift U V l b := by
  induction l using Nat.twoStepInduction generalizing a b with
  | zero => rfl
  | one => simp only [homogeneousWeightLift, sub_mul]
  | more l ih _ =>
    simp only [homogeneousWeightLift, ih]
    ring

theorem actual_weighted_representatives_have_same_residue (U V : R)
    (hV : IsLeftRegular V)
    (hU : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({V} : Set R)) U))
    (l : ℕ) (w : R) (a b : ℕ → R)
    (ha : w - homogeneousWeightLift U V l a ∈ weightIdeal U V (l+1))
    (hb : w - homogeneousWeightLift U V l b ∈ weightIdeal U V (l+1))
    (j : ℕ) (hj : 2*j ≤ l) :
    Ideal.Quotient.mk (pairIdeal U V) (a j) = Ideal.Quotient.mk (pairIdeal U V) (b j) := by
  have h : homogeneousWeightLift U V l (fun j => a j - b j) =
      (w - homogeneousWeightLift U V l b) - (w - homogeneousWeightLift U V l a) := by
    rw [homogeneousWeightLift_sub]
    ring
  exact Ideal.Quotient.eq.mpr (homogeneous_weight_residues_unique U V hV hU l _
    (h.symm ▸ (weightIdeal U V (l+1)).sub_mem hb ha) j hj)

theorem actual_weighted_native_coefficients_exist_unique (U V : R)
    (hV : IsLeftRegular V)
    (hU : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({V} : Set R)) U))
    (l : ℕ) (w : R) (hw : w ∈ weightIdeal U V l) :
    ∃! c : Fin (l/2+1) → R ⧸ pairIdeal U V,
      ∃ a : ℕ → R, (w - homogeneousWeightLift U V l a ∈ weightIdeal U V (l+1)) ∧
        c = fun j => Ideal.Quotient.mk (pairIdeal U V) (a j.val) := by
  obtain ⟨a, ha⟩ := weighted_classes_have_homogeneous_representatives U V l w hw
  refine ⟨fun j => Ideal.Quotient.mk (pairIdeal U V) (a j.val), ⟨a, ha, rfl⟩, ?_⟩
  rintro c ⟨b, hb, rfl⟩
  funext j
  have hj : j.val < l/2+1 := j.isLt
  exact actual_weighted_representatives_have_same_residue U V hV hU l w b a hb ha j.val (by omega)

theorem actual_weighted_coefficients_agree_under_restriction {S : Type u} [CommRing S]
    (f : R →+* S) (U V : R) (hfU : f U = 0) (hfV : f V = 0)
    (hV : IsLeftRegular V)
    (hU : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({V} : Set R)) U))
    (l : ℕ) (w : R) (a b : ℕ → R)
    (ha : w - homogeneousWeightLift U V l a ∈ weightIdeal U V (l+1))
    (hb : w - homogeneousWeightLift U V l b ∈ weightIdeal U V (l+1))
    (j : ℕ) (hj : 2*j ≤ l) :
    f (a j) = f (b j) := by
  have hker : pairIdeal U V ≤ RingHom.ker f := by
    apply sup_le
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hfU))
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hfV))
  let g : (R ⧸ pairIdeal U V) →+* S := Ideal.Quotient.lift _ f hker
  have h := actual_weighted_representatives_have_same_residue U V hV hU l w a b ha hb j hj
  exact congrArg g h

end
end EPIPaperI.CobleWeightedActualCoefficientClasses
