import EPIPaperICommonLineCoverRationalOverlap

/-! I, §§7–8. Choose and lift an extra point from the lower marked chart. The point automatically avoids the mark, and the additional line has the two required restrictions. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped AlgebraicGeometry TensorProduct
universe u
variable {X Y Z : Scheme.{u}} {U : X.Opens}
    {g : Y ⟶ X} {p : Z ⟶ Y} {I : X.IdealSheafData} {J : Z.IdealSheafData}
open EPI.Incidence.Coble.TwoWeights.Lift (outside_ideal)
open Scheme.IdealSheafData
open EPI.NativeSmoothTraitHorizontalSection
variable {k : Type u} [Field k] [X.Over (Spec (.of (PowerSeries k)))]
    [IsSeparated (X ↘ Spec (.of (PowerSeries k)))]
    {σ : Spec (.of (PowerSeries k)) ⟶ X} {C : Scheme.{u}} {i : C ⟶ X}
    {ν : Z ⟶ C} [Z.Over (Spec (.of k))]
    {M : Z.Modules} {O O' : Z.Opens} {ι : Type} {d : ι → ℤ}
    {A : AffineFrame k ι M O} {B : AffineFrame k ι M O'}
    {j : ν ⁻¹ᵁ (i ⁻¹ᵁ U) ⟶ O} {φ : Polynomial k →+* Γ(C,i ⁻¹ᵁ U)}
attribute [local instance] openAlgebra
open IsLocalRing

section
/-! The ideal and coordinate of the marked chart alone separate every point of the reciprocal overlap from the marked special point. -/
theorem Diagonal.away_from_mark (h : Diagonal A B d)
    (s : σ ≫ (X ↘ Spec (.of (PowerSeries k))) = 𝟙 _) (u : ⊤ ≤ σ ⁻¹ᵁ U)
    (a : IsAffineOpen (i ⁻¹ᵁ U))
    (e : (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,a⟩ = Ideal.span {φ Polynomial.X})
    (f : (ν.app (i ⁻¹ᵁ U)).hom.comp φ = A.onOverlap j)
    (q : Spec (.of k) ⟶ Z) (v : ⊤ ≤ q ⁻¹ᵁ O) (w : ⊤ ≤ q ⁻¹ᵁ O') :
    (origin k ≫ σ) (closedPoint k) ≠ ((q ≫ ν) ≫ i) (closedPoint k) := by
  have k₀ : ((σ.ker.comap i).support : Set C) ⊆ i ⁻¹ᵁ U := by
    rw [support_comap,TopologicalSpace.Closeds.coe_preimage]
    exact Set.preimage_mono (covered_mark σ s u)
  have z := h.off_zero ν a j k₀ (r:=φ Polynomial.X)
    (by rw [e];exact Ideal.subset_span (Set.mem_singleton _)) (DFunLike.congr_fun f Polynomial.X)
  let y := closedPoint k
  have w₀ : ν (q y) ∉ (σ.ker.comap i).support :=
    z (show q y ∈ O ⊓ O' from ⟨v (Set.mem_univ y),w (Set.mem_univ y)⟩)
  rw [support_comap] at w₀
  change i (ν (q y)) ∉ σ.ker.support at w₀
  intro m
  apply w₀
  change i (ν (q y)) ∈ (σ.ker.support : Set X)
  rw [Scheme.Hom.support_ker]
  exact subset_closure ⟨origin k y,m⟩
end

section
/-! The isomorphism over the marked chart and reciprocal coordinates provide a rational point that differs from the marking, in the same chart. -/
variable [C.Over (Spec (.of k))] [IsIntegral Z] [Infinite k]
    [IsIso (ν ∣_ (i ⁻¹ᵁ U))] (H : IsPullback i (C ↘ Spec (.of k))
      (X ↘ Spec (.of (PowerSeries k))) (origin k))
include H

theorem Diagonal.moving_point (h : Diagonal A B d)
    (s : σ ≫ (X ↘ Spec (.of (PowerSeries k))) = 𝟙 _) (u : ⊤ ≤ σ ⁻¹ᵁ U)
    (a : IsAffineOpen (i ⁻¹ᵁ U))
    (e : (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,a⟩ = Ideal.span {φ Polynomial.X})
    (f : (ν.app (i ⁻¹ᵁ U)).hom.comp φ = A.onOverlap j)
    (a₀ : IsAffineOpen O) (a₁ : IsAffineOpen O') :
    ∃ q : Spec (.of k) ⟶ Z, q ≫ (Z ↘ Spec (.of k)) = 𝟙 _ ∧
      ⊤ ≤ q ⁻¹ᵁ O ∧ ⊤ ≤ q ⁻¹ᵁ O' ∧ ⊤ ≤ (q ≫ ν) ⁻¹ᵁ (i ⁻¹ᵁ U) ∧
      (origin k ≫ σ) (closedPoint k) ≠ ((q ≫ ν) ≫ i) (closedPoint k) := by
  obtain ⟨p,_,w,_⟩ := pullback_mark i H σ s
  have y : p (closedPoint k) ∈ i ⁻¹ᵁ U := by
    change (p ≫ i) (closedPoint k) ∈ U
    rw [w]
    exact u (Set.mem_univ (origin k (closedPoint k)))
  have n : Nonempty (ν ⁻¹ᵁ (i ⁻¹ᵁ U)) := ⟨inv (ν ∣_ (i ⁻¹ᵁ U)) ⟨_,y⟩⟩
  obtain ⟨q,hq,k₀,k₁,r⟩ := A.choose_on_overlap B a₀ a₁ n
  exact ⟨q,hq,k₀,k₁,r,h.away_from_mark s u a e f q k₀ k₁⟩
end

section
/-! The inverse-image map of functions remains bijective on every smaller marked open, with no assumption on the global normalization morphism. -/
theorem functions_on_iso (ν : Z ⟶ C) {V W : C.Opens} [IsIso (ν ∣_ V)]
    (h : W ≤ V) : Function.Bijective (ν.app W) := by
  let D := V.ι ⁻¹ᵁ W
  have e : V.ι ''ᵁ D = W := by
    rw [show D = V.ι ⁻¹ᵁ W from rfl,Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι,inf_eq_right.mpr h]
  have k : IsIso ((ν ∣_ V).app D) := by infer_instance
  rw [morphismRestrict_app] at k
  have z : IsIso (ν.app (V.ι ''ᵁ D)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ (Z.presheaf.map
      (eqToHom (image_morphismRestrict_preimage ν V D)).op) inferInstance k
  rw [e] at z
  exact ConcreteCategory.bijective_of_isIso _
end

section
/-! A smooth marked chart and the lower comparison supply the point and the additional line with both pole identifications. The base field need only be infinite. -/
variable {R : Scheme.{u}} {π : R ⟶ Y}
    [C.Over (Spec (.of k))] [IsIntegral Z] [Infinite k] [ν.IsOver (Spec (.of k))]
    [IsSeparated (Z ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Z ↘ Spec (.of k))]
    {L F : Type u} [Field L] [Field F] [Algebra (PowerSeries k) L] [Algebra L F]
    [Y.Over (Spec (.of L))] [R.Over (Spec (.of F))]
    [IsSeparated (R ↘ Spec (.of F))] [SmoothOfRelativeDimension 1 (R ↘ Spec (.of F))]
    (H : IsPullback i (C ↘ Spec (.of k)) (X ↘ Spec (.of (PowerSeries k))) (origin k))
    (G : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries k)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L))))
    (E : IsPullback π (R ↘ Spec (.of F)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L F))))
    [IsIso (ν ∣_ (i ⁻¹ᵁ U))] [IsAffine U.toScheme]
    [SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of (PowerSeries k))))]
include H G E
open IsLocalRing

theorem Diagonal.choose_pole (h : Diagonal A B d)
    (s : σ ≫ (X ↘ Spec (.of (PowerSeries k))) = 𝟙 _) (u : ⊤ ≤ σ ⁻¹ᵁ U)
    (a : IsAffineOpen (i ⁻¹ᵁ U))
    (e : (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,a⟩ = Ideal.span {φ Polynomial.X})
    (f : (ν.app (i ⁻¹ᵁ U)).hom.comp φ = A.onOverlap j)
    (a₀ : IsAffineOpen O) (a₁ : IsAffineOpen O') :
    ∃ (U' : X.Opens) (J₀ : InvertibleSheaf X) (q : Spec (.of k) ⟶ Z) (cq : q.ker.IsEffectiveCartier)
      (r : Spec (.of F) ⟶ R) (cr : r.ker.IsEffectiveCartier),
      IsAffineOpen U' ∧ U' ≤ U ∧ ⊤ ≤ σ ⁻¹ᵁ U' ∧ r ≫ (R ↘ Spec (.of F)) = 𝟙 _ ∧
      q ≫ (Z ↘ Spec (.of k)) = 𝟙 _ ∧ ⊤ ≤ q ⁻¹ᵁ O ∧ ⊤ ≤ q ⁻¹ᵁ O' ∧
      Function.Bijective (ν.app (i ⁻¹ᵁ U')) ∧
      Nonempty (LineFrame J₀.obj U') ∧
      Nonempty ((lineOn ν (lineOn i J₀)).obj ≅ (withPole cq).obj) ∧
      Nonempty ((lineOn π (lineOn g J₀)).obj ≅ (withPole cr).obj) := by
  obtain ⟨q,hq,j₀,j₁,v,ne⟩ := h.moving_point H s u a e f a₀ a₁
  obtain ⟨U',J₀,cq,r,cr,b,i',w,p,z,l,o⟩ := one_horizontal_pole H G E s u q hq
    (i ⁻¹ᵁ U) v U v ne
  exact ⟨U',J₀,q,cq,r,cr,b,i',w,p,hq,j₀,j₁,functions_on_iso ν (i.preimage_mono i'),z,l,o⟩
end

end
end EPI.FastChain.LineCover
