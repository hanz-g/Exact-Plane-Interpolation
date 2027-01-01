import EPIPaperICommonNormalDiskBase093
import TauCeti.AlgebraicGeometry.Blowup.CenterFiber

/-! Paper I, Section 2. The flat family parameter and the inner Cartier equation give a weakly regular pair. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData RingTheory.Sequence
open EPI.ExtRow.Thickening
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}

section
/-! Lift a regular equation across a regular hypersurface to a pair in the specified order. -/
variable {R S : Type u} [CommRing R] [CommRing S]
  (f : R →+* S) (s : Function.Surjective f)
  (t : R) (ht : IsSMulRegular R t) (ker : RingHom.ker f = Ideal.span {t})
include s ht ker

theorem pair_regular (b : R) (hb : IsSMulRegular S (f b)) : IsWeaklyRegular R [t,b] := by
  rw [isWeaklyRegular_cons_iff,isWeaklyRegular_singleton_iff]
  refine ⟨ht,?_⟩
  change IsSMulRegular (QuotSMulTop t R) b
  unfold QuotSMulTop
  rw [← Submodule.ideal_span_singleton_smul,Ideal.smul_eq_mul,Ideal.mul_top,← ker]
  let e := RingHom.quotientKerEquivOfSurjective (f:=f) s
  intro x y h
  apply e.injective
  apply hb
  change Ideal.Quotient.mk (RingHom.ker f) b * x =
    Ideal.Quotient.mk (RingHom.ker f) b * y at h
  have u := congrArg e h
  rw [map_mul,map_mul] at u
  exact u

theorem lift_pair (c : S) (hc : IsSMulRegular S c) :
    ∃ b : R, IsWeaklyRegular R [t,b] ∧
      Ideal.ofList [t,b] = (Ideal.span {c}).comap f := by
  obtain ⟨b,rfl⟩ := s c
  refine ⟨b,pair_regular f s t ht ker b hc,?_⟩
  rw [← Set.image_singleton (f:=⇑f),← Ideal.map_span,Ideal.comap_map_of_surjective f s]
  change _ = Ideal.span {b} ⊔ RingHom.ker f
  rw [ker,sup_comm,← Ideal.span_insert]
  simp [Ideal.ofList]
  rfl
end

section
/-! The scheme-theoretic closed fibre of a flat power series deformation is effective Cartier. -/
variable (j : Y ⟶ X) (q : Y ⟶ Spec (.of K))
  (p : X ⟶ Spec (.of (PowerSeries K))) [Flat p]
  (sq : IsPullback j q p (zeroTime K))
include sq

theorem special_cartier : j.ker.IsEffectiveCartier := by
  let R := PowerSeries K
  let ρ := CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))
  have r := fibre_ideal p ρ sq PowerSeries.constantCoeff_surj
  change j.ker = ofIdealTop ((RingHom.ker (PowerSeries.constantCoeff (R:=K))).map (baseScalar p)) at r
  rw [r,origin_kernel,Ideal.map_span,Set.image_singleton]
  apply isEffectiveCartier_ofIdealTop_span_singleton
  intro U
  let f := (X.presheaf.map U.val.leTop.op).hom.comp (baseScalar p)
  let _ : Algebra R Γ(X,U.val) := f.toAlgebra
  let _ : Module.Flat R Γ(X,U.val) := flat_scalar p U.val U.property
  have hx : (PowerSeries.X : R) ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_iff_ne_zero.mpr PowerSeries.X_ne_zero
  have a : IsSMulRegular Γ(X,U.val) (PowerSeries.X : R) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors hx
  exact fun _ _ h => a h
end

section
/-! A common affine neighbourhood for two nested effective Cartier equations. -/
variable (j : Y ⟶ X) [IsClosedImmersion j]

/-- Shrink the two Cartier charts just once, in the outer scheme. -/
theorem nested_equations (I : Y.IdealSheafData) (a : I.IsEffectiveCartier)
    (b : j.ker.IsEffectiveCartier) (y : Y) :
    ∃ U : X.affineOpens, j y ∈ U.val ∧
      (∃ t : Γ(X,U.val), IsSMulRegular Γ(X,U.val) t ∧ j.ker.ideal U = Ideal.span {t}) ∧
      ∃ c : Γ(Y,j ⁻¹ᵁ U.val), IsSMulRegular Γ(Y,j ⁻¹ᵁ U.val) c ∧
        I.ideal ⟨j ⁻¹ᵁ U.val,U.property.preimage j⟩ = Ideal.span {c} := by
  obtain ⟨V,hV,c,hc,iv⟩ := a y
  obtain ⟨W,hW,t,ht,iw⟩ := b (j y)
  obtain ⟨Q,hQ,e⟩ := j.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp V.val.isOpen
  let O : X.Opens := ⟨Q,hQ⟩
  have u : j y ∈ O := by
    change y ∈ j ⁻¹' Q
    rw [e]; exact hV
  obtain ⟨U,r,v,l⟩ := exists_isAffineOpen_mem_and_subset
    (show j y ∈ W.val ⊓ O from ⟨hW,u⟩)
  let A : X.affineOpens := ⟨U,r⟩
  let B : Y.affineOpens := ⟨_,r.preimage j⟩
  have h : A.val ≤ W.val := l.trans inf_le_left
  have k : B.val ≤ V.val := by
    intro z hz
    change z ∈ (V.val : Set Y)
    rw [← e]
    exact (l hz).2
  exact ⟨A,v,⟨_,W.property.isSMulRegular_map h ht,j.ker.ideal_eq_span_singleton_of_le h iw⟩,
    _,V.property.isSMulRegular_map k hc,I.ideal_eq_span_singleton_of_le k iv⟩
end

section
/-! Every curve point has an ambient affine neighbourhood cut out by a weakly regular pair. -/
variable (j : Y ⟶ X) [IsClosedImmersion j]
variable (i : Z ⟶ Y) [IsClosedImmersion i]

theorem pair_comap (U : X.affineOpens) :
    (i ≫ j).ker.ideal U =
      (i.ker.ideal ⟨j ⁻¹ᵁ U.val,U.property.preimage j⟩).comap (j.app U.val).hom := by
  let V : Y.affineOpens := ⟨j ⁻¹ᵁ U.val,U.property.preimage j⟩
  rw [Scheme.Hom.ker_apply,Scheme.Hom.ker_apply]
  exact (RingHom.comap_ker (i.app V.val).hom (j.app U.val).hom).symm

/-- A regular sequence of length two for the composite of two
Cartier embeddings. The parameter is first, in the specified order. -/
theorem nested_pair (hi : i.ker.IsEffectiveCartier) (hj : j.ker.IsEffectiveCartier) (y : Y) :
    ∃ U : X.affineOpens, j y ∈ U.val ∧ ∃ t b : Γ(X,U.val),
      IsWeaklyRegular Γ(X,U.val) [t,b] ∧ Ideal.ofList [t,b] = (i ≫ j).ker.ideal U := by
  obtain ⟨U,hy,⟨t,ht,h⟩,c,hc,k⟩ := nested_equations j i.ker hi hj y
  rw [Scheme.Hom.ker_apply] at h
  refine ⟨U,hy,t,?_⟩
  rw [pair_comap,k]
  exact lift_pair (j.app U.val).hom (j.app_surjective _ U.property) t ht h c hc
end

end
end EPI.Incidence.Coble.NormalPencil
