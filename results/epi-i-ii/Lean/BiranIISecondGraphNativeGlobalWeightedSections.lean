import BiranIISecondGraphNativeGlobalWeightedCompatibility
import BiranIISecondGraphNativeGlobalWeightedSection
import BiranIISecondGraphNativeWeightedChartInjective
import BiranIISecondGraphNativeTwoOpenCover

/-! Actual global sections of the nonnegative native Rees twist on the
two-pivot affine graph blowup. The bijection is the canonical homogeneous
section map from the original ideal power, not a dimension equality or
a computation in an isomorphic model. -/
namespace BiranII.SecondGraphNativeGlobalWeightedSections
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open BiranII.SecondGraphNativeWeightedAwayEqualizer BiranII.SecondGraphNativeGlobalWeightedSection
open BiranII.SecondGraphNativeGlobalWeightedCompatibility BiranII.SecondGraphNativeTwoOpenCover
open BiranII.NativeProjWeightedChartReadback BiranII.SecondGraphNativeWeightedChartInjective
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem native_graph_global_positive_weighted_sections_bijective
    (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (ha0 : a ∈ R⁰) (hb0 : b ∈ R⁰)
    (hbar : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) b ∈
      (R ⧸ Ideal.span ({a} : Set R))⁰) (n : ℕ) :
    Function.Bijective (nativeGraphGlobalWeightedSection J n) := by
  let G := reesAlgebra.grade J
  let f := reesAlgebra.monomialDegreeOne ha
  let g := reesAlgebra.monomialDegreeOne hb
  let hf : f ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade ha
  let hg : g ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade hb
  let U := Proj.basicOpen G f
  let V := Proj.basicOpen G g
  let M := Proj.twistingSheaf G (n : ℤ)
  let rU : Γ(M,⊤) → Γ(M,U) := fun s => M.presheaf.map U.leTop.op s
  let rV : Γ(M,⊤) → Γ(M,V) := fun s => M.presheaf.map V.leTop.op s
  let zU := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) f hf U le_rfl
  let zV := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) g hg V le_rfl
  let eF := Proj.awayToSection G f
  let eG := Proj.awayToSection G g
  have readF (t : ↥(J ^ n)) :
      rU (nativeGraphGlobalWeightedSection J n t) =
        (eF (nativeWeightedAwayCoefficient J ha n t)) • zU :=
    native_graph_global_weighted_section_on_same_pivot J ha n t
  have readG (t : ↥(J ^ n)) :
      rV (nativeGraphGlobalWeightedSection J n t) =
        (eG (nativeWeightedAwayCoefficient J hb n t)) • zV :=
    native_graph_global_weighted_section_on_same_pivot J hb n t
  constructor
  · intro s t h
    have h' := congrArg rU h
    rw [readF, readF] at h'
    let frame := Proj.twistingSheaf.epiThinChartSectionsLinearEquiv (n : ℤ) f hf U le_rfl
    have hR : eF (nativeWeightedAwayCoefficient J ha n s) =
        eF (nativeWeightedAwayCoefficient J ha n t) := frame.injective h'
    have hA := nativeProjAwayToSection_injective G hf Nat.one_pos hR
    exact native_weighted_away_coefficient_injective J ha ha0 n hA
  · intro s
    let u := nativeTwistChartCoeff G hf (n : ℤ) (rU s)
    let v := nativeTwistChartCoeff G hg (n : ℤ) (rV s)
    have hUV := native_graph_global_weighted_coefficients_compatible J ha hb n s
    obtain ⟨c, hcU, hcV⟩ :=
      native_graph_weighted_away_pair_descends J ha hb hJ ha0 hb0 hbar n u v hUV
    have hU : rU (nativeGraphGlobalWeightedSection J n c) = rU s := by
      rw [readF, ← hcU]
      exact native_twist_chart_coeff_frame G hf (n : ℤ) (rU s)
    have hV : rV (nativeGraphGlobalWeightedSection J n c) = rV s := by
      rw [readG, ← hcV]
      exact native_twist_chart_coeff_frame G hg (n : ℤ) (rV s)
    refine ⟨c, ?_⟩
    apply Proj.twistingSheaf.ext
    intro x
    have htop : U ⊔ V = ⊤ := native_graph_named_pivots_cover J ha hb hJ
    have hx : x.val ∈ U ⊔ V := htop.symm ▸ x.property
    change x.val ∈ U ∨ x.val ∈ V at hx
    rcases hx with h | h
    · exact congrArg (fun v : Γ(M,U) => v.val ⟨x.val,h⟩) hU
    · exact congrArg (fun v : Γ(M,V) => v.val ⟨x.val,h⟩) hV

end
end BiranII.SecondGraphNativeGlobalWeightedSections
