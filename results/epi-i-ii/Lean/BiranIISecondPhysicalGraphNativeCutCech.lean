import BiranIISecondPhysicalGraphRegularPairAfterCut
import BiranIISecondGraphNativeWeightedSectionDifference
import BiranIISecondGraphNativeTwoOpenCover

/-! On the literal native marked parameter-zero graph chart, the two
actual translated pivots give a two-affine cover and the actual weighted
restriction difference is onto. This is the local Čech calculation;
no derived cohomology is inferred here. -/
namespace BiranII.SecondPhysicalGraphNativeCutCech
open AlgebraicGeometry CategoryTheory Opposite
open BiranII.SecondPhysicalGraphQuotientCoeff BiranII.SecondPhysicalGraphRegularPairAfterCut
open BiranII.SecondGraphNativeWeightedSectionDifference BiranII.SecondGraphNativeTwoOpenCover
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_marked_cut_graph_cech_difference_surjective
    {C B : Type u} [CommRing C] [CommRing B] [Algebra (P C) B]
    [Module.Flat (P C) B] (L : Ideal C) (q : Fin 2 → C) (J : Ideal B)
    (hJ : J = (RingHom.ker (MvPolynomial.eval q)).map (algebraMap (P C) B)) :
    let f : B →+* chartCut B L := Ideal.Quotient.mk _
    let J₀ := J.map f
    let a : chartCut B L := cutTranslatedGraphCoeff B L q (MvPolynomial.X 0)
    let b : chartCut B L := cutTranslatedGraphCoeff B L q (MvPolynomial.X 1)
    let G := reesAlgebra.grade J₀
    ∃ (ha : a ∈ J₀) (hb : b ∈ J₀),
      let x := reesAlgebra.monomialDegreeOne ha
      let y := reesAlgebra.monomialDegreeOne hb
      let U := Proj.basicOpen G x
      let V := Proj.basicOpen G y
      let W := Proj.basicOpen G (x * y)
      let hU : W ≤ U := Proj.basicOpen_mono G _ _ ⟨y,rfl⟩
      let hV : W ≤ V := Proj.basicOpen_mono G _ _ ⟨x,mul_comm x y⟩
      U ⊔ V = ⊤ ∧ IsAffineOpen U ∧ IsAffineOpen V ∧
      ∀ n : ℕ, let M := Proj.twistingSheaf G (n : ℤ)
        Function.Surjective (fun p : Γ(M,U) × Γ(M,V) =>
          M.presheaf.map (homOfLE hU).op p.1 - M.presheaf.map (homOfLE hV).op p.2) := by
  intro f J₀ a b G
  have hh : Ideal.span ({a,b} : Set (chartCut B L)) = J₀ :=
    (actual_second_physical_graph_regular_pair_after_cut L q J hJ).1
  have ha : a ∈ J₀ := hh ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hb : b ∈ J₀ := hh ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact ⟨ha,hb,native_graph_named_pivots_cover J₀ ha hb hh,
    Proj.isAffineOpen_basicOpen G _ (reesAlgebra.monomialDegreeOne_mem_grade ha) Nat.one_pos,
    Proj.isAffineOpen_basicOpen G _ (reesAlgebra.monomialDegreeOne_mem_grade hb) Nat.one_pos,
    fun n => native_second_graph_weighted_twist_section_difference J₀ ha hb hh n⟩

end
end BiranII.SecondPhysicalGraphNativeCutCech
