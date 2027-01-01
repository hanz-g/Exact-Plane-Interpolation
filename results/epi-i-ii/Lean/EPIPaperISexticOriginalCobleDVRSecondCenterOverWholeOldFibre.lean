import EPIPaperISexticOriginalCobleDVRSecondCenterAffinePair
import EPIPaperISexticOriginalCobleOldStrictTransformRegularAtlas
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-! At every point of the actual glued original old fibre, the actual
second centre has ambient affine equations τ,g with g regular after
reduction. This does not assert τ regular on the entire ambient family
and does not construct a replacement global second Proj. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

private theorem regular_restrict_actual_affines {X : Scheme.{u}} {U V : X.affineOpens}
    (h : V.val ≤ U.val) {a : Γ(X,U.val)} (ha : IsRegular a) :
    IsRegular (X.presheaf.map (homOfLE h).op a) := by
  let B := Γ(X,V.val)
  let R := Γ(X,U.val)
  let res : R ⟶ B := X.presheaf.map (homOfLE h).op
  have hpre : V.val ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ U.val := h
  let _ : Algebra R B := res.hom.toAlgebra
  let _ : Module.Flat R B := by
    change res.hom.Flat
    exact (𝟙 X : X ⟶ X).flat_appLE U.property V.property hpre
  have hreg : IsSMulRegular B a := Module.Flat.isSMulRegular_of_isRegular ha
  have hleft : IsLeftRegular (res a) := by
    intro b c hbc
    apply hreg
    simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hbc
  refine ⟨hleft, ?_⟩
  intro b c hbc
  apply hleft
  simpa only [mul_comm (res a)] using hbc

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem originalCobleDVRSecondCenter_two_equations_at_every_old_point
    (x : OriginalCobleGluedOldArm K) :
    ∃ U : (originalCobleDVRFirstGlued K v).affineOpens,
      originalCobleDVROldToFirst K v x ∈ U.val ∧
      ∃ g : Γ(originalCobleDVRFirstGlued K v,U.val),
        IsRegular (originalCobleDVRSecondAffineReduction K v U g) ∧
        (originalCobleDVRSecondCenter K v).ideal U =
          Ideal.span (insert (originalCobleDVRSecondAffineTau K v U) (Set.singleton g)) := by
  let Y := originalCobleDVRFirstGlued K v
  let Old := OriginalCobleGluedOldArm K
  let j : Old ⟶ Y := originalCobleDVROldToFirst K v
  let _ : IsClosedImmersion j := originalCobleDVROldToFirst_isClosedImmersion K v
  obtain ⟨W, hxW, a, ha, hW⟩ := originalCobleOldStrictTransform_regular_principal_everywhere K x
  obtain ⟨Q, hQ, hQW⟩ := j.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp W.val.isOpen
  let V : Y.Opens := ⟨Q,hQ⟩
  have hxV : j x ∈ V := by
    change x ∈ j ⁻¹' Q
    rw [hQW]
    exact hxW
  obtain ⟨U₀, hUa, hxU₀, hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let U : Y.affineOpens := ⟨U₀,hUa⟩
  let Uold := originalCobleDVRSecondAffineOldOpen K v U
  have hUW : Uold.val ≤ W.val := by
    intro z hz
    have hz' : j z ∈ Q := hUV (show j z ∈ U₀ from hz)
    have hzQ : z ∈ j ⁻¹' Q := hz'
    change z ∈ (W.val : Set Old)
    rw [← hQW]
    exact hzQ
  let ρ : Γ(Old,W.val) ⟶ Γ(Old,Uold.val) := Old.presheaf.map (homOfLE hUW).op
  let b := ρ a
  have hb : IsRegular b := regular_restrict_actual_affines hUW ha
  let F := originalCobleDVRSecondAffineReduction K v U
  let D := originalCobleStrictTransformIdeal K
  let J := (originalCobleDVRSecondCenter K v).ideal U
  let τ := originalCobleDVRSecondAffineTau K v U
  have hF : Function.Surjective F := originalCobleDVRSecondAffineReduction_surjective K v U
  have hk : RingHom.ker F = Ideal.span (Set.singleton τ) :=
    originalCobleDVRSecondAffineReduction_kernel K v U
  obtain ⟨g, hg⟩ := hF b
  have hD : D.ideal Uold = Ideal.span (Set.singleton b) := by
    calc
      _ = (D.ideal W).map ρ.hom := (D.map_ideal hUW).symm
      _ = (Ideal.span (Set.singleton a)).map ρ.hom := congrArg (Ideal.map ρ.hom) hW
      _ = _ := (Ideal.map_span ρ.hom (Set.singleton a)).trans
        (congrArg Ideal.span (Set.image_singleton (f := ⇑ρ.hom) (a := a)))
  have hgspan : (Ideal.span (Set.singleton g)).map F = Ideal.span (Set.singleton b) :=
    (Ideal.map_span F (Set.singleton g)).trans
      ((congrArg Ideal.span (Set.image_singleton (f := ⇑F) (a := g))).trans
        (congrArg (fun u => Ideal.span (Set.singleton u)) hg))
  have hJ : J = (Ideal.span (Set.singleton b)).comap F :=
    (originalCobleDVRSecondAffineCenter_comap K v U).trans (congrArg (Ideal.comap F) hD)
  refine ⟨U, hxU₀, g, hg.symm ▸ hb, ?_⟩
  calc
    J = ((Ideal.span (Set.singleton g)).map F).comap F :=
      hJ.trans (congrArg (Ideal.comap F) hgspan.symm)
    _ = Ideal.span (Set.singleton g) ⊔ RingHom.ker F :=
      Ideal.comap_map_of_surjective F hF _
    _ = Ideal.span (Set.singleton τ) ⊔ Ideal.span (Set.singleton g) := by
      rw [hk, sup_comm]
    _ = _ := (Ideal.span_insert τ (Set.singleton g)).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
