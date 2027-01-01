import BiranIISecondGraphNativeGlobalWeightedSections

/-! Weight zero of the independently checked native Rees section
theorem is the actual structure sheaf comparison over the original
coefficient projection, not only a trivial set-bijection. -/
namespace BiranII.SecondGraphNativeStructureSections
open AlgebraicGeometry CategoryTheory Opposite Polynomial
open BiranII.SecondGraphNativeGlobalWeightedSection BiranII.SecondGraphNativeGlobalWeightedSections
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

private def powerZeroCoeff (J : Ideal R) : R ≃ ↥(J ^ 0) where
  toFun r := ⟨r,by simp⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv x := Subtype.ext rfl

theorem actual_native_graph_weight_zero_reads_structure (J : Ideal R) (c : R) :
    let G := reesAlgebra.grade J
    let g := Proj.toSpecCoeff G
    (Proj.sectionsLinearEquivTwistingSheafZero G ⊤)
      (g.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv c)) =
        nativeGraphGlobalWeightedSection J 0 (powerZeroCoeff J c) := by
  intro G g
  let u := g.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv c)
  let t : G 0 := ⟨⟨Polynomial.monomial 0 c,
    reesAlgebra.monomial_mem.mpr (by simp)⟩,reesAlgebra.monomial_mem_grade (by simp)⟩
  apply Proj.twistingSheaf.ext
  intro x
  change ((Proj.sectionsLinearEquivTwistingSheafZero G ⊤) u).val x =
    (Proj.toTwistingSheaf G (rfl : (0 : ℤ) = 0) ⊤ t).val x
  let _ := x.val.isPrime
  have hc : (algebraMap R (reesAlgebra J)) c = t.val := by
    apply Subtype.ext
    change Polynomial.C c = Polynomial.monomial 0 c
    exact (Polynomial.monomial_zero_left (a := c)).symm
  calc
    _ = (u.val x).val := Proj.sectionsLinearEquivTwistingSheafZero_apply_apply ⊤ u x
    _ = Localization.mk (algebraMap R (reesAlgebra J) c) 1 :=
      Proj.val_toSpecCoeff_appTop_apply (𝒜 := G) c x
    _ = Localization.mk t.val 1 :=
      congrArg (fun z : reesAlgebra J => Localization.mk z (1 : x.val.asHomogeneousIdeal.toIdeal.primeCompl)) hc
    _ = _ := (Proj.toTwistingSheaf_apply_apply (𝒜 := G)
      (rfl : (0 : ℤ) = 0) ⊤ t x).symm

theorem actual_native_graph_structure_global_sections
    (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (ha0 : a ∈ R⁰) (hb0 : b ∈ R⁰)
    (hbar : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) b ∈
      (R ⧸ Ideal.span ({a} : Set R))⁰) :
    Function.Bijective ((Proj.toSpecCoeff (reesAlgebra.grade J)).appTop) := by
  let G := reesAlgebra.grade J
  let e := Proj.sectionsLinearEquivTwistingSheafZero G ⊤
  let p := (Proj.toSpecCoeff G).appTop
  let q := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
  have hComp : Function.Bijective (fun x : R => e (p (q x))) := by
    have hp := native_graph_global_positive_weighted_sections_bijective J ha hb hJ ha0 hb0 hbar 0
    apply (congrArg Function.Bijective (funext (actual_native_graph_weight_zero_reads_structure J))).mpr
    exact hp.comp (powerZeroCoeff J).bijective
  have hPQ : Function.Bijective (fun x : R => p (q x)) :=
    (Function.Bijective.of_comp_iff' e.bijective (fun x : R => p (q x))).mp hComp
  exact (Function.Bijective.of_comp_iff p (ConcreteCategory.bijective_of_isIso q)).mp hPQ

end
end BiranII.SecondGraphNativeStructureSections
