import EPIPaperICommonLineCoverLocalParameter

/-! I, §§7–8. A normalized affine coordinate vanishing at the marked point generates its actual ideal. A smooth section over any local base is principal on a smaller neighbourhood of its entire image. -/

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
variable {X Y C : Scheme.{u}} {U : X.Opens} {V : X.Modules}
    {m : ℕ} {w : ℕ → ℕ} {g : Y ⟶ X} {i : C ⟶ X}
variable {O : X.Opens} {ι : Type} {T : X.Modules}
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open Scheme.IdealSheafData
attribute [local instance] openAlgebra

section
/-! Lift the mark itself through the isomorphism locus, preserving its residue field. -/
variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (g : Y ⟶ X) [g.IsOver (Spec (.of k))] [IsIso (g ∣_ U)]

theorem normalized_point (p : Spec (.of k) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 _) (u : ⊤ ≤ p ⁻¹ᵁ U) :
    ∃ q : Spec (.of k) ⟶ Y, q ≫ (Y ↘ Spec (.of k)) = 𝟙 _ ∧ q ≫ g = p ∧
      ⊤ ≤ q ⁻¹ᵁ (g ⁻¹ᵁ U) := by
  let l : Spec (.of k) ⟶ U := IsOpenImmersion.lift U.ι p (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact u (Set.mem_univ x))
  let q := l ≫ inv (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι
  have w : q ≫ g = p := by
    dsimp only [q]
    rw [Category.assoc,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc]
    exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨q,?_,w,?_⟩
  · rw [← (inferInstance : g.IsOver (Spec (.of k))).comp_over,← Category.assoc,w,hp]
  change ⊤ ≤ (q ≫ g) ⁻¹ᵁ U
  rwa [w]
end

section
/-! On a normalized affine line a coordinate vanishing at the mark cuts it out scheme-theoretically. -/
variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (g : Y ⟶ X) [g.IsOver (Spec (.of k))] [IsIso (g ∣_ U)]
    [IsSeparated (X ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))] [IsIntegral Y]
    {M : Y.Modules} {O' : Y.Opens} {j : g ⁻¹ᵁ U ⟶ O'}
    {A : AffineFrame k ι M O'} {φ : Polynomial k →+* Γ(X,U)}

theorem parameter_cuts_point (p : Spec (.of k) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 _) (u : ⊤ ≤ p ⁻¹ᵁ U)
    (h : IsAffineOpen U) (a : IsAffineOpen O')
    (f : (g.app U).hom.comp φ = A.onOverlap j)
    (e : φ Polynomial.X ∈ p.ker.ideal ⟨U,h⟩) :
    φ Polynomial.X ≠ 0 ∧ p.ker.ideal ⟨U,h⟩ = Ideal.span {φ Polynomial.X} := by
  obtain ⟨q,hq,w,r⟩ := normalized_point g p hp u
  have : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id hq
  have : IsClosedImmersion (q ≫ g) := w.symm ▸ p.isClosedImmersion_of_comp_eq_id hp
  have : IsAffine U.toScheme := h
  have b : IsAffineOpen (g ⁻¹ᵁ U) := IsAffine.of_isIso (g ∣_ U)
  have l : ⊤ ≤ q ⁻¹ᵁ O' := le_trans r (q.preimage_mono j.le)
  have m : g.app U (φ Polynomial.X) = baseMap j (A.poly Polynomial.X) :=
    DFunLike.congr_fun f Polynomial.X
  have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨q (IsLocalRing.closedPoint k),r (Set.mem_univ _)⟩⟩
  constructor
  · intro y
    rw [y,map_zero] at m
    apply Polynomial.X_ne_zero (R:=k)
    apply A.poly.injective
    apply map_injective_of_isIntegral Y j
    exact m.symm.trans (by rw [map_zero,map_zero])
  rw [← w] at e ⊢
  apply composite_equation g h q b
  have d : g.app U (φ Polynomial.X) ∈ q.ker.ideal ⟨g ⁻¹ᵁ U,b⟩ := by
    rw [Scheme.Hom.ker_apply,RingHom.mem_ker] at e ⊢
    exact e
  rw [readAt_ker r,RingHom.mem_ker,m,readAt_shrink r j l] at d
  have z : A.atPoint l = 0 := d
  have y := A.point_ideal l hq a
  rw [z,map_zero,sub_zero] at y
  rw [m]
  exact restrict_parameter j a b y
end

section
/-! For a smooth marked chart over a local base, find one affine carrying the equation and containing the entire section, inside any prescribed neighbourhood. -/
variable {R : CommRingCat.{u}} [IsLocalRing R] {π : X ⟶ Spec R} [IsSeparated π]
    {σ : Spec R ⟶ X}

theorem principal_mark [SmoothOfRelativeDimension 1 (U.ι ≫ π)]
    (s : σ ≫ π = 𝟙 _) (inside : ⊤ ≤ σ ⁻¹ᵁ U) (o : ⊤ ≤ σ ⁻¹ᵁ O) :
    σ.ker.IsEffectiveCartier ∧ ∃ W : X.affineOpens, W.val ≤ O ∧ ⊤ ≤ σ ⁻¹ᵁ W.val ∧
      ∃ x : Γ(X,W.val), σ.ker.ideal W = Ideal.span {x} := by
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id s
  have d := Scheme.Hom.isRelativeEffectiveCartier_ker_of_comp_eq_id σ s U (by
    rintro _ ⟨x,rfl⟩
    exact inside (Set.mem_univ x))
  obtain ⟨W,h,w,x,_,e⟩ := d.1.exists_eq_span_singleton_le O
    (x:=σ (IsLocalRing.closedPoint R)) (o (Set.mem_univ _))
  exact ⟨d.1,W,h,(Scheme.preimage_eq_top_of_closedPoint_mem σ w).ge,x,e⟩
end

section
/-! Recover the full equation of the closed marked point from just vanishing of the normalization coordinate. -/
open EqualRay
variable {k : Type u} [Field k] [X.Over (Spec (.of (PowerSeries k)))]
    [IsSeparated (X ↘ Spec (.of (PowerSeries k)))] [C.Over (Spec (.of k))]
    {σ : Spec (.of (PowerSeries k)) ⟶ X}
    {Z : Scheme.{u}} [IsIntegral Z] {ν : Z ⟶ C} [IsIso (ν ∣_ (i ⁻¹ᵁ U))]
    {φ : Polynomial k →+* Γ(C,i ⁻¹ᵁ U)}
    (a : IsPullback i (C ↘ Spec (.of k))
      (X ↘ Spec (.of (PowerSeries k))) (origin k))
    (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries k))) = 𝟙 _)
include a sσ
variable [Z.Over (Spec (.of k))] [IsSeparated (Z ↘ Spec (.of k))] [ν.IsOver (Spec (.of k))]
    {M : Z.Modules} {O' : Z.Opens} {j : ν ⁻¹ᵁ (i ⁻¹ᵁ U) ⟶ O'}
    {A : AffineFrame k ι M O'}

theorem section_parameter (inside : ⊤ ≤ σ ⁻¹ᵁ U)
    (h : IsAffineOpen (i ⁻¹ᵁ U)) (b : IsAffineOpen O')
    (f : (ν.app (i ⁻¹ᵁ U)).hom.comp φ = A.onOverlap j)
    (e : φ Polynomial.X ∈ (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,h⟩) :
    φ Polynomial.X ≠ 0 ∧ (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,h⟩ = Ideal.span {φ Polynomial.X} := by
  obtain ⟨p,r,w,l⟩ := pullback_mark i a σ sσ
  have : IsSeparated (C ↘ Spec (.of k)) := MorphismProperty.of_isPullback a inferInstance
  rw [← l] at e ⊢
  apply parameter_cuts_point ν p r _ h b f e
  change ⊤ ≤ (p ≫ i) ⁻¹ᵁ U
  rw [w]
  exact fun _ _ => inside (Set.mem_univ _)
end

end
end EPI.FastChain.LineCover
