import EPI.JetRank
import Mathlib.RingTheory.Localization.FractionRing

/-! Universal very-general Hasse interpolation cannot have larger
kernel than any specialization in a field extension of K. The
matrix is the original integral atSites matrix, and the proof
uses the same actual labelled minor before and after coefficient
evaluation. No assumption that a particular arc is itself general. -/
noncomputable section
namespace EPIShared.ActualAtSitesMatrix
open BiranII MvPolynomial EPIShared.MarkedRankOpen
set_option autoImplicit false
universe u w
variable (K : Type u) [Field K] {ι : Type w} [Fintype ι]
abbrev GenericMarkRing := MvPolynomial (ι × Bool) K
abbrev GenericMarkField := FractionRing (GenericMarkRing K (ι := ι))

def universalGenericMarks : ι → GenericMarkField K (ι := ι) × GenericMarkField K (ι := ι) :=
  fun i => (algebraMap (GenericMarkRing K (ι := ι)) (GenericMarkField K (ι := ι)) (MvPolynomial.X (i,true)),
    algebraMap (GenericMarkRing K (ι := ι)) (GenericMarkField K (ι := ι)) (MvPolynomial.X (i,false)))

omit [Fintype ι] in
theorem specialize_universal_generic_marks :
    specialize (universalGenericMarks K (ι := ι)) =
      (algebraMap (GenericMarkRing K (ι := ι)) (GenericMarkField K (ι := ι))).comp
        (MvPolynomial.map (Int.castRingHom K)) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp only [specialize,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval_C]
    change (z : GenericMarkField K (ι := ι)) =
      (algebraMap (GenericMarkRing K (ι := ι)) (GenericMarkField K (ι := ι))) (MvPolynomial.C (z : K))
    exact (map_intCast (algebraMap (GenericMarkRing K (ι := ι)) (GenericMarkField K (ι := ι))) z).symm.trans
      (congrArg (algebraMap (GenericMarkRing K (ι := ι)) (GenericMarkField K (ι := ι)))
        (map_intCast (MvPolynomial.C : K →+* GenericMarkRing K (ι := ι)) z).symm)
  · rintro ⟨i,b⟩
    cases b <;> simp [specialize,universalGenericMarks,components]

omit [Fintype ι] in
theorem specialize_field_extension_factors
    {L : Type u} [Field L] (e : K →+* L) (p : ι → L × L) :
    specialize p = (MvPolynomial.eval₂Hom e (components p)).comp (MvPolynomial.map (Int.castRingHom K)) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp only [specialize,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval_C,MvPolynomial.eval₂Hom_C]
    change (z : L) = e (z : K)
    exact (map_intCast e z).symm
  · intro i
    simp only [specialize,RingHom.comp_apply,MvPolynomial.map_X,MvPolynomial.eval_X,MvPolynomial.eval₂Hom_X']

theorem rank_universal_generic_ge_field_extension
    {L : Type u} [Field L] (e : K →+* L) (p : ι → L × L) (n : ι → ℕ) (d : ℕ) :
    ((universalMatrix ℤ n d).map (specialize p)).rank ≤
      ((universalMatrix ℤ n d).map (specialize (universalGenericMarks K (ι := ι)))).rank := by
  let A := universalMatrix ℤ n d
  let r := (A.map (specialize p)).rank
  obtain ⟨rows,cols,hNZ⟩ := (le_rank_iff_minor (r := r) A (specialize p)).mp le_rfl
  apply (le_rank_iff_minor (r := r) A (specialize (universalGenericMarks K (ι := ι)))).mpr
  refine ⟨rows,cols,?_⟩
  intro hz
  apply hNZ
  rw [specialize_universal_generic_marks K,RingHom.comp_apply] at hz
  have hzero : MvPolynomial.map (Int.castRingHom K) ((A.submatrix rows cols).det) = 0 :=
    (IsFractionRing.injective (GenericMarkRing K (ι := ι)) (GenericMarkField K (ι := ι)))
      (hz.trans (map_zero (algebraMap (GenericMarkRing K (ι := ι)) (GenericMarkField K (ι := ι)))).symm)
  rw [specialize_field_extension_factors K e p,RingHom.comp_apply,hzero,map_zero]

theorem planeDim_universal_generic_le_field_extension
    {L : Type u} [Field L] (e : K →+* L) (p : ι → L × L) (n : ι → ℕ) (d : ℕ) :
    planeDim n (universalGenericMarks K (ι := ι)) d ≤ planeDim n p d := by
  have hG := rank_add_planeDim n (universalGenericMarks K (ι := ι)) d
  have hP := rank_add_planeDim n p d
  have hR := rank_universal_generic_ge_field_extension K e p n d
  omega

end EPIShared.ActualAtSitesMatrix
