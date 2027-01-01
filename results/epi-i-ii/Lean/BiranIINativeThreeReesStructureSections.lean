import BiranIINativeThreeReesLaurentSections
import BiranIISecondGraphNativeStructureSections
import Mathlib.Tactic.FinCases

/-! The canonical structure-section comparison on the actual
three-coordinate polynomial-origin Rees blowup. All three actual
singleton charts have one common Laurent readback; the common support
has no negative exponent. This is the original coefficient map, not a
dimension comparison or a separate scheme. -/
namespace BiranII.NativeThreeReesStructureSections
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial TopologicalSpace
open BiranII.NativeThreeReesLaurentFraction BiranII.NativeThreeReesLaurentSections
open BiranII.PlaneLaurentFractionCode
open BiranII.SecondGraphNativeGlobalWeightedSection BiranII.SecondGraphNativeStructureSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

abbrev oneExp (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 1
abbrev S (i : Fin 3) := U k (oneExp i)

theorem degree_oneExp (i : Fin 3) : (oneExp i).degree = 1 := Finsupp.degree_single i 1
theorem pos_oneExp (i : Fin 3) : 0 < (oneExp i).degree := (degree_oneExp i).symm ▸ Nat.one_pos

theorem denominator_oneExp_eq_named (i : Fin 3) :
    denominator k (oneExp i) =
      reesAlgebra.monomialDegreeOne
        (Ideal.subset_span (⟨i,rfl⟩ : (MvPolynomial.X i : base k) ∈
          Set.range (MvPolynomial.X : Fin 3 → base k))) := by
  apply Subtype.ext
  rw [denominator_coe,reesAlgebra.coe_monomialDegreeOne,degree_oneExp]
  rfl

theorem native_three_rees_cover : (⨆ i : Fin 3, S k i) = ⊤ := by
  change (⨆ i : Fin 3, Proj.basicOpen (grade k) (denominator k (oneExp i))) = ⊤
  apply Proj.iSup_basicOpen_eq_top
  rw [reesAlgebra.irrelevant_eq_span_monomialDegreeOne
    (I := origin k) (s := (MvPolynomial.X : Fin 3 → base k)) rfl]
  apply Ideal.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i,denominator_oneExp_eq_named k i⟩

def globalCoeff (c : base k) : Γ(O k,⊤) :=
  nativeGraphGlobalWeightedSection (origin k) 0 ⟨c,by simp⟩

private theorem globalCoeff_restriction (i : Fin 3) (c : base k) :
    res k (show S k i ≤ ⊤ from le_top) (globalCoeff k c) =
      fraction k (oneExp i) 0
        (gradeOfCoeff k c (show c ∈ origin k ^ (0*(oneExp i).degree) by simp)) := by
  let a : grade k 0 := gradeOfCoeff k c (by simp)
  have h := Proj.res_toTwistingSheaf (𝒜 := grade k) (rfl : (0 : ℤ) = 0)
    (homOfLE (show S k i ≤ ⊤ from le_top)) a
  let b : grade k (0*(oneExp i).degree) := gradeOfCoeff k c (by simp)
  have hab : a.val = b.val := by
    apply Subtype.ext
    change Polynomial.monomial 0 c = Polynomial.monomial (0*(oneExp i).degree) c
    exact congrArg (fun d : ℕ => Polynomial.monomial d c) (Nat.zero_mul _).symm
  have h' : Proj.toTwistingSheaf (grade k) (rfl : (0 : ℤ) = 0) (S k i) a =
      fraction k (oneExp i) 0 b := by
    have hCross : denominator k (oneExp i)^0 * a.val = 1 * b.val := by
      simpa only [pow_zero,one_mul] using hab
    rw [Proj.toTwistingSheaf_eq_const]
    unfold fraction
    exact Proj.twistingSheaf.const_ext (𝒜 := grade k) (n := (0 : ℤ)) (U := S k i)
      (i := 0) (j := 0) (i' := 0*(oneExp i).degree) (j' := 0*(oneExp i).degree)
      (h := by simp) (h' := by simp) (hr := a.property) (hs := SetLike.GradedOne.one_mem)
      (hr' := b.property) (hs' := denominator_pow_grade k (oneExp i) 0)
      (hU := by simp [Proj.basicOpen_one]) (hU' := open_le_power k (oneExp i) 0)
      hCross
  exact h.trans h'

private theorem globalCoeff_code (i : Fin 3) (c : base k) :
    sectionCode k (oneExp i) (pos_oneExp i)
      (res k (show S k i ≤ ⊤ from le_top) (globalCoeff k c)) =
      planeFractionLaurent 0 c := by
  have h := actual_section_code_any_fraction k (oneExp i) (pos_oneExp i) _ 0 _
    (globalCoeff_restriction k i c)
  refine h.trans ?_
  change planeFractionLaurent (0 • oneExp i) (gradeCoeff k (gradeOfCoeff k c _)) = _
  rw [gradeCoeff_gradeOfCoeff,zero_smul]

private theorem res_comp {V W Z : (Xr k).Opens} (h₁ : V ≤ W) (h₂ : W ≤ Z)
    (s : Γ(O k,Z)) : res k h₁ (res k h₂ s) = res k (h₁.trans h₂) s := by
  change (O k).presheaf.map (homOfLE h₁).op ((O k).presheaf.map (homOfLE h₂).op s) = _
  have h := ConcreteCategory.congr_hom
    ((O k).presheaf.map_comp (homOfLE h₂).op (homOfLE h₁).op) s
  exact h.symm

private theorem global_code_same (i j : Fin 3) (s : Γ(O k,⊤)) :
    sectionCode k (oneExp i) (pos_oneExp i) (res k (show S k i ≤ ⊤ from le_top) s) =
      sectionCode k (oneExp j) (pos_oneExp j) (res k (show S k j ≤ ⊤ from le_top) s) := by
  let m := oneExp i + oneExp j
  have hm : 0 < m.degree := by
    have h : m.degree = 2 := by simp only [m,map_add,degree_oneExp]
    exact h.symm ▸ Nat.succ_pos 1
  have he := open_add k (oneExp i) (oneExp j)
  have hi : U k m ≤ S k i := he.le.trans inf_le_left
  have hj : U k m ≤ S k j := he.le.trans inf_le_right
  have h₁ := actual_section_code_restriction k (oneExp i) m (pos_oneExp i) hm hi
    (res k (show S k i ≤ ⊤ from le_top) s)
  have h₂ := actual_section_code_restriction k (oneExp j) m (pos_oneExp j) hm hj
    (res k (show S k j ≤ ⊤ from le_top) s)
  rw [res_comp] at h₁ h₂
  exact h₁.symm.trans h₂

private theorem global_code_nonnegative (s : Γ(O k,⊤)) :
    let F := sectionCode k (oneExp 0) (pos_oneExp 0) (res k (show S k 0 ≤ ⊤ from le_top) s)
    ∀ e ∈ F.support, ∀ i : Fin 3, 0 ≤ e i := by
  intro F e he i
  have hh : e ∈ (sectionCode k (oneExp 1) (pos_oneExp 1)
      (res k (show S k 1 ≤ ⊤ from le_top) s)).support := by
    rw [← global_code_same k 0 1 s]
    exact he
  fin_cases i
  · exact (actual_section_code_support k (oneExp 1) (pos_oneExp 1) _).2 e hh 0 (by simp [oneExp])
  · exact (actual_section_code_support k (oneExp 0) (pos_oneExp 0) _).2 e he 1 (by simp [oneExp])
  · exact (actual_section_code_support k (oneExp 0) (pos_oneExp 0) _).2 e he 2 (by simp [oneExp])

theorem native_three_rees_global_structure_coeff_bijective :
    Function.Bijective (globalCoeff k) := by
  constructor
  · intro a b h
    have hs := congrArg (fun t : Γ(O k,⊤) =>
      sectionCode k (oneExp 0) (pos_oneExp 0) (res k (show S k 0 ≤ ⊤ from le_top) t)) h
    rw [globalCoeff_code,globalCoeff_code] at hs
    exact plane_fraction_laurent_injective 0 hs
  · intro s
    let F := sectionCode k (oneExp 0) (pos_oneExp 0) (res k (show S k 0 ≤ ⊤ from le_top) s)
    have hF : (↑F.support : Set (Fin 3 → ℤ)) ⊆ Set.range (planeFractionExponent 0) := by
      intro e he
      let d : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => Int.toNat (e i))
      refine ⟨d,?_⟩
      funext i
      change (Int.toNat (e i) : ℤ) - ((0 : Fin 3 →₀ ℕ) i : ℤ) = e i
      rw [Finsupp.zero_apply,Nat.cast_zero,sub_zero,Int.toNat_of_nonneg
        (global_code_nonnegative k s e he i)]
    obtain ⟨a,ha⟩ := (Finsupp.mem_range_embDomain_iff (planeFractionExponent 0) F).mpr hF
    let c : base k := AddMonoidAlgebra.ofCoeff a
    have hc : planeFractionLaurent 0 c = F := ha
    have hs (i : Fin 3) :
        res k (show S k i ≤ ⊤ from le_top) (globalCoeff k c) =
          res k (show S k i ≤ ⊤ from le_top) s := by
      apply actual_section_code_injective k (oneExp i) (pos_oneExp i)
      rw [globalCoeff_code, hc]
      exact global_code_same k 0 i s
    refine ⟨c,?_⟩
    apply Proj.twistingSheaf.ext
    intro x
    have hx : x.val ∈ ⨆ i : Fin 3, S k i := (native_three_rees_cover k).symm ▸ x.property
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    exact congrArg (fun v : Γ(O k,S k i) => v.val ⟨x.val,hi⟩) (hs i)

theorem actual_native_three_rees_structure_global_sections :
    Function.Bijective ((Proj.toSpecCoeff (grade k)).appTop) := by
  let G := grade k
  let e := Proj.sectionsLinearEquivTwistingSheafZero G ⊤
  let p := (Proj.toSpecCoeff G).appTop
  let q := (Scheme.ΓSpecIso (CommRingCat.of (base k))).inv
  have hc : Function.Bijective (fun x : base k => e (p (q x))) := by
    apply (congrArg Function.Bijective (funext
      (actual_native_graph_weight_zero_reads_structure (origin k)))).mpr
    exact native_three_rees_global_structure_coeff_bijective k
  have hpq : Function.Bijective (fun x : base k => p (q x)) :=
    (Function.Bijective.of_comp_iff' e.bijective _).mp hc
  exact (Function.Bijective.of_comp_iff p (ConcreteCategory.bijective_of_isIso q)).mp hpq

end
end BiranII.NativeThreeReesStructureSections
