import EPIPaperICommonLineCoverPoleBaseChange
import EPIPaperIActualNativeDistinctSmoothTraitSections

/-! I, §§7.5–8.1. One smooth point off the markings on the special normalization gives the horizontal twist, its marked frame on a subchart and both pole identifications. -/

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
variable {k : Type u} [Field k] {a : X ⟶ Spec (.of (PowerSeries k))} [IsSeparated a]
    {σ : Spec (.of (PowerSeries k)) ⟶ X}

section
/-! Through any prescribed rational point of the smooth locus on the closed fibre, lift a section of the actual trait, with its Cartier ideal. -/
abbrev origin (k : Type u) [Field k] : Spec (.of k) ⟶ Spec (.of (PowerSeries k)) :=
  Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=k)))

theorem smooth_lift (r : Spec (.of k) ⟶ X) (h : r ≫ a = origin k)
    (W : X.Opens) [IsAffine W.toScheme] [SmoothOfRelativeDimension 1 (W.ι ≫ a)]
    (v : ⊤ ≤ r ⁻¹ᵁ W) :
    ∃ Q : Spec (.of (PowerSeries k)) ⟶ X,
      Q ≫ a = 𝟙 _ ∧ origin k ≫ Q = r ∧ Q.ker.IsRelativeEffectiveCartier a := by
  let y : Spec (.of k) ⟶ W := IsOpenImmersion.lift W.ι r (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact v (Set.mem_univ x))
  have w : y ≫ W.ι = r := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨l,c,b,_,e⟩ := actual_native_smooth_trait_horizontal_section k a W y
    (by rw [← Category.assoc,w,h])
  exact ⟨_,b,(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.ι) c).trans w),e⟩
end

section
/-! The extra line and its special identification are forced by a smooth point on the normalization, away from the nonisomorphism locus. -/
variable [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))] [p.IsOver (Spec (.of k))]
    [IsSeparated (Z ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Z ↘ Spec (.of k))]
    (H : IsPullback g (Y ↘ Spec (.of k)) a (origin k))
include H

theorem lift_from_normalization (q : Spec (.of k) ⟶ Z)
    (hq : q ≫ (Z ↘ Spec (.of k)) = 𝟙 _)
    (B : Y.Opens) [IsIso (p ∣_ B)] (j : ⊤ ≤ (q ≫ p) ⁻¹ᵁ B)
    (W : X.Opens) [IsAffine W.toScheme] [SmoothOfRelativeDimension 1 (W.ι ≫ a)]
    (v : ⊤ ≤ ((q ≫ p) ≫ g) ⁻¹ᵁ W) :
    ∃ (Q : Spec (.of (PowerSeries k)) ⟶ X)
      (c : Q.ker.IsEffectiveCartier) (cq : q.ker.IsEffectiveCartier),
      Q ≫ a = 𝟙 _ ∧ origin k ≫ Q = (q ≫ p) ≫ g ∧
      q.ker = Q.ker.comap (p ≫ g) ∧
      Nonempty ((lineOn p (lineOn g (withPole c))).obj ≅ (withPole cq).obj) := by
  have f : (q ≫ p) ≫ (Y ↘ Spec (.of k)) = 𝟙 _ := by simp [hq]
  have u : ((q ≫ p) ≫ g) ≫ a = origin k := by
    rw [Category.assoc,H.w,←Category.assoc,f,Category.id_comp]
  obtain ⟨Q,s,r,c⟩ := smooth_lift _ u W v
  have e := normalized_cut H Q s B q j f r.symm
  have cq := rational_cartier (K:=k) (I:=q.ker) ⟨q,hq,rfl⟩
  exact ⟨Q,c.1,cq,s,r,e,pole_composite p g c.1 cq e.symm⟩
end

section
/-! A marked affine chart, possibly made smaller, carries a frame of the new pole line. It covers the whole marked trait and is disjoint from Q. -/
open IsLocalRing

theorem origin_closed (k : Type u) [Field k] :
    origin k (closedPoint k) = closedPoint (PowerSeries k) := by
  have : IsLocalHom (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=k))).hom :=
    IsLocalHom.of_surjective _ (fun x => ⟨PowerSeries.C x,PowerSeries.constantCoeff_C _⟩)
  exact Spec_closedPoint

theorem avoid_section (s : σ ≫ a = 𝟙 _) (Q : Spec (.of (PowerSeries k)) ⟶ X)
    (t : Q ≫ a = 𝟙 _) (d : Q.ker.IsEffectiveCartier)
    (h : (origin k ≫ σ) (closedPoint k) ≠ (origin k ≫ Q) (closedPoint k))
    (u : ⊤ ≤ σ ⁻¹ᵁ U) :
    ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ U ∧ ⊤ ≤ σ ⁻¹ᵁ W ∧
      W ≤ Q.ker.support.compl ∧ Nonempty (LineFrame (withPole d).obj W) := by
  let x := closedPoint (PowerSeries k)
  have dx : σ x ≠ Q x := by
    change σ (origin k (closedPoint k)) ≠ Q (origin k (closedPoint k)) at h
    rwa [origin_closed] at h
  have b := (actual_native_sections_disjoint_of_distinct_closedPoint a σ Q s t dx).1
  have e : IsClosedImmersion Q := Q.isClosedImmersion_of_comp_eq_id t
  have m : σ x ∈ Q.ker.support.compl := by
    change σ x ∉ (Q.ker.support : Set X)
    rw [Scheme.Hom.support_ker,Q.isClosedEmbedding.isClosed_range.closure_eq]
    exact Set.disjoint_left.mp b (Set.mem_range_self x)
  obtain ⟨W,w,j,k⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show σ x ∈ U ⊓ Q.ker.support.compl from ⟨u (Set.mem_univ x),m⟩)
  exact ⟨W,w,k.trans inf_le_left,(Scheme.preimage_eq_top_of_closedPoint_mem σ j).ge,
    k.trans inf_le_right,pole_away d (k.trans inf_le_right)⟩
end

section
/-! One old smooth point of the closed normalization supplies the entire extra line, its local frame and both pole identifications. The chart may be chosen inside any prescribed marked neighbourhood. -/
variable {C R : Scheme.{u}} {i : C ⟶ X} {ν : Z ⟶ C} {π : R ⟶ Y}
    [C.Over (Spec (.of k))] [Z.Over (Spec (.of k))] [ν.IsOver (Spec (.of k))]
    [IsSeparated (Z ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Z ↘ Spec (.of k))]
    {L F : Type u} [Field L] [Field F] [Algebra (PowerSeries k) L] [Algebra L F]
    [Y.Over (Spec (.of L))] [R.Over (Spec (.of F))]
    [IsSeparated (R ↘ Spec (.of F))] [SmoothOfRelativeDimension 1 (R ↘ Spec (.of F))]
    (H : IsPullback i (C ↘ Spec (.of k)) a (origin k))
    (G : IsPullback g (Y ↘ Spec (.of L)) a
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L))))
    (E : IsPullback π (R ↘ Spec (.of F)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L F))))
include H G E
open IsLocalRing

theorem one_horizontal_pole (s : σ ≫ a = 𝟙 _) (u : ⊤ ≤ σ ⁻¹ᵁ U)
    (q : Spec (.of k) ⟶ Z) (hq : q ≫ (Z ↘ Spec (.of k)) = 𝟙 _)
    (B : C.Opens) [IsIso (ν ∣_ B)] (j : ⊤ ≤ (q ≫ ν) ⁻¹ᵁ B)
    (W : X.Opens) [IsAffine W.toScheme] [SmoothOfRelativeDimension 1 (W.ι ≫ a)]
    (v : ⊤ ≤ ((q ≫ ν) ≫ i) ⁻¹ᵁ W)
    (ne : (origin k ≫ σ) (closedPoint k) ≠ ((q ≫ ν) ≫ i) (closedPoint k)) :
    ∃ (U' : X.Opens) (J₀ : InvertibleSheaf X) (cq : q.ker.IsEffectiveCartier)
      (r : Spec (.of F) ⟶ R) (cr : r.ker.IsEffectiveCartier),
      IsAffineOpen U' ∧ U' ≤ U ∧ ⊤ ≤ σ ⁻¹ᵁ U' ∧ r ≫ (R ↘ Spec (.of F)) = 𝟙 _ ∧
      Nonempty (LineFrame J₀.obj U') ∧
      Nonempty ((lineOn ν (lineOn i J₀)).obj ≅ (withPole cq).obj) ∧
      Nonempty ((lineOn π (lineOn g J₀)).obj ≅ (withPole cr).obj) := by
  obtain ⟨Q,d,cq,t,x,_,c⟩ := lift_from_normalization H q hq B j W v
  obtain ⟨r,cr,hr,_,_,l⟩ := geometric_pole G E Q t d
  obtain ⟨U',b,w,p,_,h⟩ := avoid_section s Q t d (by rw [x]; exact ne) u
  exact ⟨U',withPole d,cq,r,cr,b,w,p,hr,h,c,l⟩
end

end
end EPI.FastChain.LineCover
