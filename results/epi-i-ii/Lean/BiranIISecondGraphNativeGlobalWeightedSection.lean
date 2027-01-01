import BiranIIProjActualPositiveHomogeneousFrameReadback
import BiranIISecondGraphNativeWeightedAwayEqualizer
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen

/-! The original global homogeneous section built from a member of
the native ideal power, with its precise f^n-normalized coefficient on
the same named basic open. -/
namespace BiranII.SecondGraphNativeGlobalWeightedSection
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization Polynomial
open BiranII.SecondGraphNativeWeightedAwayEqualizer
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def nativeGraphGlobalWeightedSection (J : Ideal R) (n : ℕ) (s : ↥(J ^ n)) :
    Γ(Proj.twistingSheaf (reesAlgebra.grade J) (n : ℤ), ⊤) :=
  Proj.toTwistingSheaf (reesAlgebra.grade J) rfl ⊤
    ⟨⟨monomial n s.val, reesAlgebra.monomial_mem.mpr s.property⟩,
      reesAlgebra.monomial_mem_grade s.property⟩

theorem native_graph_global_weighted_section_on_same_pivot
    (J : Ideal R) {a : R} (ha : a ∈ J) (n : ℕ) (s : ↥(J ^ n)) :
    let G := reesAlgebra.grade J
    let f := reesAlgebra.monomialDegreeOne ha
    let hf : f ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade ha
    let U := Proj.basicOpen G f
    (Proj.twistingSheaf G (n : ℤ)).presheaf.map U.leTop.op (nativeGraphGlobalWeightedSection J n s) =
      (Proj.awayToSection G f (nativeWeightedAwayCoefficient J ha n s)) •
        Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) f hf U le_rfl := by
  intro G f hf U
  let F : G n := ⟨⟨monomial n s.val, reesAlgebra.monomial_mem.mpr s.property⟩,
    reesAlgebra.monomial_mem_grade s.property⟩
  have hRes : (Proj.twistingSheaf G (n : ℤ)).presheaf.map U.leTop.op
      (nativeGraphGlobalWeightedSection J n s) = Proj.toTwistingSheaf G rfl U F :=
    Proj.res_toTwistingSheaf rfl U.leTop F
  exact hRes.trans
    (BiranII.ProjActualPositiveHomogeneousFrameReadback.actual_native_positive_homogeneous_frame_readback
      G hf n F)

end
end BiranII.SecondGraphNativeGlobalWeightedSection
