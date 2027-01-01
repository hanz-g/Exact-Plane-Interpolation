import BiranIINativeMarkedReesIntersectionDifference
import BiranIISecondGraphNativeTwoOpenCover
import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-! Actual all-positive structure cohomology vanishing on a two-generator affine Rees Proj.
Reuse the signed difference on the literal native intersection and the official Mayer-Vietoris
cohomology. No new Cech comparison, no regularity premise for the vanishing, and no import of
the full global blowup cohomology module. -/
namespace EPI.NativeTwoGeneratedReesStructureAcyclic
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open BiranII.NativeMarkedReesIntersectionDifference BiranII.SecondGraphNativeTwoOpenCover
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_two_generated_rees_structure_positive_zero
    {R : Type u} [CommRing R] (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (n : ℕ) (hn : 0 < n) :
    Subsingleton (Cohomology (SheafOfModules.unit (Proj (grade J)).ringCatSheaf) n) := by
  let G := grade J
  let X := Proj G
  let M : X.Modules := Proj.twistingSheaf G 0
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let e : O ≅ M := Proj.unitIsoTwistingSheafZero G
  apply (Scheme.Modules.subsingleton_cohomology_congr e n).mpr
  let _ : O.IsQuasicoherent := TauCeti.AlgebraicGeometry.isQuasicoherent_structureSheaf X
  let _ : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e inferInstance
  let a1 := monomialDegreeOne ha
  let b1 := monomialDegreeOne hb
  let U := Proj.basicOpen G a1
  let V := Proj.basicOpen G b1
  have hCov : U ⊔ V = ⊤ := native_graph_named_pivots_cover J ha hb hJ
  have hAU : IsAffineOpen U :=
    Proj.isAffineOpen_basicOpen G _ (monomialDegreeOne_mem_grade ha) Nat.one_pos
  have hAV : IsAffineOpen V :=
    Proj.isAffineOpen_basicOpen G _ (monomialDegreeOne_mem_grade hb) Nat.one_pos
  by_cases h : n = 1
  · subst n
    have hAcycU : Subsingleton (cohomologyOn M 1 U) :=
      subsingleton_cohomologyOn_succ_of_isAffineOpen M hAU 0
    have hAcycV : Subsingleton (cohomologyOn M 1 V) :=
      subsingleton_cohomologyOn_succ_of_isAffineOpen M hAV 0
    have hD : Function.Surjective (fun p : Γ(M,U) × Γ(M,V) =>
        M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op p.1 -
        M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op p.2) :=
      actual_native_marked_rees_intersection_difference J ha hb hJ 0
    have hRange : (mayerVietorisSectionsDifference M U V).range = ⊤ := by
      apply AddMonoidHom.range_eq_top.mpr
      intro s
      obtain ⟨p,hp⟩ := hD s
      exact ⟨p,(mayerVietorisSectionsDifference_apply M U V p.1 p.2).trans hp⟩
    have hQ : Subsingleton (Γ(M,U ⊓ V) ⧸ (mayerVietorisSectionsDifference M U V).range) := by
      rw [hRange]
      exact QuotientAddGroup.subsingleton_quotient_top
    exact (sectionsQuotientEquivCohomologyOne M U V hCov hAcycU hAcycV).symm.toEquiv.subsingleton
  · have hAVU : IsAffineOpen (U ⊓ V) := by
      change IsAffineOpen (Proj.basicOpen G a1 ⊓ Proj.basicOpen G b1)
      rw [← Proj.basicOpen_mul G a1 b1]
      exact Proj.isAffineOpen_basicOpen G _
        (SetLike.mul_mem_graded (monomialDegreeOne_mem_grade ha)
          (monomialDegreeOne_mem_grade hb)) (by decide)
    exact Scheme.Modules.subsingleton_cohomology_of_two_le_of_isAffineOpen M
      hAU hAV hAVU hCov n (by omega)

end
end EPI.NativeTwoGeneratedReesStructureAcyclic
