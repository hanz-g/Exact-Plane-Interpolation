import BiranIINativeCorrectedSectionGluing
import Mathlib.Tactic.FinCases

/-! Three ordered pair corrections imply the full compatibility of
the same actual native sections, via cochain reversal on the literal
commuted intersection. -/
namespace BiranII.NativeThreeOrderedPairGluing
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open BiranII.NativeCorrectedSectionGluing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}} {A B C : X.Modules}

def nativePairCorrection (f : A ⟶ B) (U V : X.Opens)
    (s : Γ(B,U)) (t : Γ(B,V)) (d : Γ(A,U)) (e : Γ(A,V)) : Prop :=
  B.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s -
    B.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op t =
    f.app (U ⊓ V) (A.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op d -
      A.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op e)

theorem reverse_native_pair_correction (f : A ⟶ B) (U V : X.Opens)
    (s : Γ(B,U)) (t : Γ(B,V)) (d : Γ(A,U)) (e : Γ(A,V))
    (h : nativePairCorrection f U V s t d e) : nativePairCorrection f V U t s e d := by
  let k : (V ⊓ U) ⟶ (U ⊓ V) := homOfLE (show V ⊓ U ≤ U ⊓ V from le_inf inf_le_right inf_le_left)
  let l : (U ⊓ V) ⟶ U := homOfLE inf_le_left
  let r : (U ⊓ V) ⟶ V := homOfLE inf_le_right
  let l' : (V ⊓ U) ⟶ V := homOfLE inf_le_left
  let r' : (V ⊓ U) ⟶ U := homOfLE inf_le_right
  have hl : k ≫ l = r' := Subsingleton.elim _ _
  have hr : k ≫ r = l' := Subsingleton.elim _ _
  change B.presheaf.map l.op s - B.presheaf.map r.op t =
    f.app (U ⊓ V) (A.presheaf.map l.op d - A.presheaf.map r.op e) at h
  have h' := congrArg (fun z => B.presheaf.map k.op z) h
  rw [map_sub, EPI.NativeSectionNaturality.restrict_comp B k l, EPI.NativeSectionNaturality.restrict_comp B k r, hl, hr,
    ← EPI.NativeSectionNaturality.app_restrict f k, map_sub, EPI.NativeSectionNaturality.restrict_comp A k l, EPI.NativeSectionNaturality.restrict_comp A k r, hl, hr] at h'
  change B.presheaf.map l'.op t - B.presheaf.map r'.op s =
    f.app (V ⊓ U) (A.presheaf.map l'.op e - A.presheaf.map r'.op d)
  simpa only [← map_neg, neg_sub] using congrArg Neg.neg h'

theorem actual_native_three_ordered_pair_gluing
    (f : A ⟶ B) (g : B ⟶ C) (hfg : f ≫ g = 0)
    (U : Fin 3 → X.Opens) (W : X.Opens) (j : ∀ i, U i ⟶ W)
    (hCov : W ≤ ⨆ i, U i) (s : Γ(C,W))
    (t : ∀ i, Γ(B,U i))
    (ht : ∀ i, g.app (U i) (t i) = C.presheaf.map (j i).op s)
    (d : ∀ i, Γ(A,U i))
    (h01 : nativePairCorrection f (U 0) (U 1) (t 0) (t 1) (d 0) (d 1))
    (h02 : nativePairCorrection f (U 0) (U 2) (t 0) (t 2) (d 0) (d 2))
    (h12 : nativePairCorrection f (U 1) (U 2) (t 1) (t 2) (d 1) (d 2)) :
    ∃ z : Γ(B,W), g.app W z = s := by
  apply actual_native_glue_corrected_section_lifts f g hfg U W j hCov s t ht d
  intro i k
  change nativePairCorrection f (U i) (U k) (t i) (t k) (d i) (d k)
  fin_cases i <;> fin_cases k
  · simp [nativePairCorrection]
  · exact h01
  · exact h02
  · exact reverse_native_pair_correction _ _ _ _ _ _ _ h01
  · simp [nativePairCorrection]
  · exact h12
  · exact reverse_native_pair_correction _ _ _ _ _ _ _ h02
  · exact reverse_native_pair_correction _ _ _ _ _ _ _ h12
  · simp [nativePairCorrection]

end
end BiranII.NativeThreeOrderedPairGluing
