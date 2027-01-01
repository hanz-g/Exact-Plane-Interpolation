import BiranIISecondGraphNativeGlobalWeightedSections

/-! The strict native homogeneous Rees section bijection respects
the actual coefficient action of the blowup projection. -/
namespace BiranII.SecondGraphNativeWeightedLinear
open AlgebraicGeometry CategoryTheory Opposite Polynomial
open BiranII.SecondGraphNativeGlobalWeightedSection BiranII.SecondGraphNativeGlobalWeightedSections
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

abbrev nativeGraphSectionCoeff (J : Ideal R) :
    R →+* Γ(Proj (reesAlgebra.grade J),⊤) :=
  (Proj.toSpecCoeff (reesAlgebra.grade J)).appTop.hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

private def homogeneousPower (J : Ideal R) (n : ℕ) (s : ↥(J ^ n)) :
    reesAlgebra.grade J n :=
  ⟨⟨monomial n s.val, reesAlgebra.monomial_mem.mpr s.property⟩,
    reesAlgebra.monomial_mem_grade s.property⟩

theorem actual_native_graph_weighted_section_add (J : Ideal R) (n : ℕ) (s t : ↥(J ^ n)) :
    nativeGraphGlobalWeightedSection J n (s+t) =
      nativeGraphGlobalWeightedSection J n s + nativeGraphGlobalWeightedSection J n t := by
  let F := Proj.toTwistingSheaf (reesAlgebra.grade J) (rfl : (n : ℤ) = (n : ℤ)) ⊤
  have he : homogeneousPower J n (s+t) = homogeneousPower J n s + homogeneousPower J n t := by
    apply Subtype.ext
    apply Subtype.ext
    change monomial n (s.val+t.val) = monomial n s.val + monomial n t.val
    exact map_add (monomial n) _ _
  change F (homogeneousPower J n (s+t)) = F (homogeneousPower J n s) + F (homogeneousPower J n t)
  exact (congrArg (fun p => F p) he).trans (map_add F _ _)

theorem actual_native_graph_weighted_section_smul (J : Ideal R) (n : ℕ) (c : R) (s : ↥(J ^ n)) :
    nativeGraphGlobalWeightedSection J n (c • s) =
      nativeGraphSectionCoeff J c • nativeGraphGlobalWeightedSection J n s := by
  let F := Proj.toTwistingSheaf (reesAlgebra.grade J) (rfl : (n : ℤ) = (n : ℤ)) ⊤
  have he : homogeneousPower J n (c • s) = c • homogeneousPower J n s := by
    apply Subtype.ext
    apply Subtype.ext
    change monomial n (c • s.val) = c • monomial n s.val
    exact (Polynomial.smul_monomial c n s.val).symm
  change F (homogeneousPower J n (c • s)) = nativeGraphSectionCoeff J c • F (homogeneousPower J n s)
  exact (congrArg (fun p => F p) he).trans
    (Proj.toSpecCoeff_appTop_smul_toTwistingSheaf (reesAlgebra.grade J)
      (rfl : (n : ℤ) = (n : ℤ)) c (homogeneousPower J n s)).symm

def nativeGraphGlobalWeightedLinearEquiv
    (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (ha0 : a ∈ R⁰) (hb0 : b ∈ R⁰)
    (hbar : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) b ∈
      (R ⧸ Ideal.span ({a} : Set R))⁰) (n : ℕ) :
    let Q := Γ(Proj.twistingSheaf (reesAlgebra.grade J) (n : ℤ),⊤)
    let _ : Module R Q := Module.compHom Q (nativeGraphSectionCoeff J)
    ↥(J ^ n) ≃ₗ[R] Q := by
  intro Q inst
  let _ : Module R Q := inst
  let F : ↥(J ^ n) →ₗ[R] Q :=
    { toFun := nativeGraphGlobalWeightedSection J n
      map_add' := actual_native_graph_weighted_section_add J n
      map_smul' := actual_native_graph_weighted_section_smul J n }
  exact LinearEquiv.ofBijective F
    (native_graph_global_positive_weighted_sections_bijective J ha hb hJ ha0 hb0 hbar n)

end
end BiranII.SecondGraphNativeWeightedLinear
