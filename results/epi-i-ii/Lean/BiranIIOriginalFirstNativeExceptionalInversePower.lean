import BiranIIOriginalFirstNativeExceptionalInverseVariable

/-! Actual powers of the original inverse-variable section. Their values
are the powers in the same homogeneous stalks. Glue using the already
checked overlap of the original degree minus one fractions. -/
namespace BiranII.OriginalFirstNativeExceptionalInversePower
open CategoryTheory AlgebraicGeometry Opposite reesAlgebra
open BiranII.OriginalFirstNativeExceptionalInverseVariable
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {A : Type u} [CommRing A] (J : Ideal A)

private theorem pivot_le_power (a : J) (n : ℕ) :
    firstNativeExceptionalInverseVariableChart J a ≤
      Proj.basicOpen (grade J) ((monomialDegreeOne a.property) ^ n) := by
  change Proj.basicOpen (grade J) (monomialDegreeOne a.property) ≤ _
  by_cases hn : n = 0
  · simp [hn]
  · rw [Proj.basicOpen_pow _ _ _ (Nat.pos_of_ne_zero hn)]

def firstNativeExceptionalInversePowerLocal (a : J) (n : ℕ) :
    Γ(Proj.twistingSheaf (grade J) (-(n : ℤ)), firstNativeExceptionalInverseVariableChart J a) :=
  Proj.twistingSheaf.const (i := n) (j := 0)
    (by simp only [Nat.cast_zero, add_neg_cancel])
    ((gradeZeroEquiv J a : reesAlgebra J) ^ n) ((monomialDegreeOne a.property) ^ n)
    (by simpa only [nsmul_eq_mul, mul_zero] using
      SetLike.pow_mem_graded n (gradeZeroEquiv J a).property)
    (by simpa only [nsmul_eq_mul, mul_one, Nat.cast_id] using
      SetLike.pow_mem_graded n (monomialDegreeOne_mem_grade a.property))
    _ (pivot_le_power J a n)

theorem actual_first_native_exceptional_inverse_power_local_value
    (a : J) (n : ℕ) (z : firstNativeExceptionalInverseVariableChart J a) :
    (firstNativeExceptionalInversePowerLocal J a n).val z =
      ((firstNativeExceptionalInverseVariableLocal J a).val z) ^ n := by
  let _ := z.val.isPrime
  exact (Localization.mk_pow n (gradeZeroEquiv J a : reesAlgebra J)
    ⟨monomialDegreeOne a.property,z.property⟩).symm

private theorem actual_inverse_power_overlap (a b : J) (n : ℕ) :
    (Proj.twistingSheaf (grade J) (-(n : ℤ))).presheaf.map (homOfLE inf_le_left).op
        (firstNativeExceptionalInversePowerLocal J a n) =
      (Proj.twistingSheaf (grade J) (-(n : ℤ))).presheaf.map (homOfLE inf_le_right).op
        (firstNativeExceptionalInversePowerLocal J b n) := by
  apply Proj.twistingSheaf.ext
  intro z
  let U := firstNativeExceptionalInverseVariableChart J a ⊓
    firstNativeExceptionalInverseVariableChart J b
  let za : firstNativeExceptionalInverseVariableChart J a := ⟨z.val,z.property.1⟩
  let zb : firstNativeExceptionalInverseVariableChart J b := ⟨z.val,z.property.2⟩
  have h := congrArg
    (fun (s : Γ(Proj.twistingSheaf (grade J) (-1), U)) => s.val z)
    (actual_first_native_exceptional_inverse_variable_overlap J a b)
  change (firstNativeExceptionalInverseVariableLocal J a).val za =
    (firstNativeExceptionalInverseVariableLocal J b).val zb at h
  change (firstNativeExceptionalInversePowerLocal J a n).val za =
    (firstNativeExceptionalInversePowerLocal J b n).val zb
  exact (actual_first_native_exceptional_inverse_power_local_value J a n za).trans
    ((congrArg (· ^ n) h).trans
      (actual_first_native_exceptional_inverse_power_local_value J b n zb).symm)

variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)

include hJ in
private theorem inverse_power_exists (n : ℕ) :
    ∃ s : Γ(Proj.twistingSheaf (grade J) (-(n : ℤ)), ⊤), ∀ i : ι,
      (Proj.twistingSheaf (grade J) (-(n : ℤ))).presheaf.map
          (firstNativeExceptionalInverseVariableChart J ⟨x i, hx i⟩).leTop.op s =
        firstNativeExceptionalInversePowerLocal J ⟨x i, hx i⟩ n := by
  let U := fun i : ι => firstNativeExceptionalInverseVariableChart J ⟨x i, hx i⟩
  let F := Proj.twistingSheaf (grade J) (-(n : ℤ))
  have hU : (⨆ i, U i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade J) (fun i : ι => monomialDegreeOne (hx i))
      (irrelevant_eq_span_monomialDegreeOne hJ).le
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (Proj (grade J)))
    U ⊤ (fun i => (U i).leTop) hU.ge
    (fun i => firstNativeExceptionalInversePowerLocal J ⟨x i, hx i⟩ n)
    (fun i l => actual_inverse_power_overlap J ⟨x i, hx i⟩ ⟨x l, hx l⟩ n)
  exact ⟨s,hs⟩

include x hx hJ in
def firstNativeExceptionalInversePower (n : ℕ) :
    Γ(Proj.twistingSheaf (grade J) (-(n : ℤ)), ⊤) :=
  (inverse_power_exists J x hx hJ n).choose

theorem actual_first_native_exceptional_inverse_power_on_chart (n : ℕ) (i : ι) :
    (Proj.twistingSheaf (grade J) (-(n : ℤ))).presheaf.map
        (firstNativeExceptionalInverseVariableChart J ⟨x i, hx i⟩).leTop.op
          (firstNativeExceptionalInversePower J x hx hJ n) =
      firstNativeExceptionalInversePowerLocal J ⟨x i, hx i⟩ n :=
  (inverse_power_exists J x hx hJ n).choose_spec i

end
end BiranII.OriginalFirstNativeExceptionalInversePower
