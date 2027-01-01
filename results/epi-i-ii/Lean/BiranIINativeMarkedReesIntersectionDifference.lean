import BiranIISecondPhysicalGraphNativeCutCech

/-! The strict graph signed-difference theorem is read on the actual
intersection of its two degree-one pivot opens, eliminating the
equivalent product-basic-open presentation. -/
open AlgebraicGeometry CategoryTheory Opposite
open BiranII.SecondGraphNativeWeightedSectionDifference
open scoped AlgebraicGeometry
namespace BiranII.NativeMarkedReesIntersectionDifference
universe u
set_option autoImplicit false
noncomputable section

private theorem signed_difference_transport {X : Scheme.{u}} (M : X.Modules)
    (U V O : X.Opens) (hO : O = U ⊓ V) (l : O ≤ U) (r : O ≤ V)
    (h : Function.Surjective (fun p : Γ(M,U) × Γ(M,V) =>
      M.presheaf.map (homOfLE l).op p.1 - M.presheaf.map (homOfLE r).op p.2)) :
    Function.Surjective (fun p : Γ(M,U) × Γ(M,V) =>
      M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op p.1 -
      M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op p.2) := by
  subst O
  exact h

theorem actual_native_marked_rees_intersection_difference
    {R : Type u} [CommRing R] (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (n : ℕ) :
    let G := reesAlgebra.grade J
    let U := Proj.basicOpen G (reesAlgebra.monomialDegreeOne ha)
    let V := Proj.basicOpen G (reesAlgebra.monomialDegreeOne hb)
    let M := Proj.twistingSheaf G (n : ℤ)
    Function.Surjective (fun p : Γ(M,U) × Γ(M,V) =>
      M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op p.1 -
      M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op p.2) := by
  intro G U V M
  let a₁ := reesAlgebra.monomialDegreeOne ha
  let b₁ := reesAlgebra.monomialDegreeOne hb
  let O := Proj.basicOpen G (a₁*b₁)
  let l : O ≤ U := Proj.basicOpen_mono G _ _ ⟨b₁,rfl⟩
  let r : O ≤ V := Proj.basicOpen_mono G _ _ ⟨a₁,mul_comm a₁ b₁⟩
  have hO : O = U ⊓ V := Proj.basicOpen_mul G a₁ b₁
  have hD : Function.Surjective (fun p : Γ(M,U) × Γ(M,V) =>
      M.presheaf.map (homOfLE l).op p.1 - M.presheaf.map (homOfLE r).op p.2) :=
    native_second_graph_weighted_twist_section_difference J ha hb hJ n
  exact signed_difference_transport M U V O hO l r hD

end
end BiranII.NativeMarkedReesIntersectionDifference
