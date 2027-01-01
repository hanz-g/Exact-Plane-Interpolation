import EPIPaperICommonAddPointChooseOrdinary

/-! I, §8.1. Lift the auxiliary point horizontally and derive both special frames on a smaller chart. No second geometric input. -/

namespace EPI.FastChain.AddPoint
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag nested)
open FirstRank SecondRank LineCover EPI.Moment
open MonoidalCategory
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped AlgebraicGeometry TensorProduct
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {U : X.Opens}
  {M : X.Modules} {m : ℕ} {w : ℕ → ℕ}
attribute [local instance] openAlgebra

section
/-! I, §8.1. Lift the chosen section through the ordinary locus, with its Cartier ideal on the special fibre. -/
open Scheme.IdealSheafData
variable {C Y : Scheme.{u}} {i : C ⟶ X} {g : Y ⟶ X} {V : X.Modules}
    [X.Over (Spec (.of (PowerSeries K)))] [C.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    [SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of (PowerSeries K))))]
    (a : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K))) (origin K))
    {σ : Spec (.of (PowerSeries K)) ⟶ X} (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
    (inside : ⊤ ≤ σ ⁻¹ᵁ U)

theorem closed_duality {I : X.IdealSheafData} {J : C.IdealSheafData}
    (d : I.IsEffectiveCartier) (v : J.IsEffectiveCartier) (e : I.comap i = J) :
    Nonempty ((pullback i).obj (withPole d).obj ⊗ J.sheaf ≅ 𝟙_ C.Modules) := by
  subst J
  have h : Nonempty ((lineOn i (withPole d)).obj ≅ (withPole v).obj) := by
    apply LineBundleClass.mk_eq_mk_iff.mp
    unfold lineOn
    rw [← LineBundleClass.pullback_mk,withPole_opposite,LineBundleClass.pullback_inv,
      d.pullback_mk_toInvertibleSheaf v,withPole_opposite]
  exact ⟨whiskerRightIso h.some _ ≪≫ poleDuality v⟩

include a sσ inside in
theorem extra_section [IsAffine U.toScheme] (q : Spec (.of K) ⟶ C) [QuasiCompact q]
    (hq : q ≫ (C ↘ Spec (.of K)) = 𝟙 _) (u : ⊤ ≤ q ⁻¹ᵁ (i ⁻¹ᵁ U))
    (ne : ∀ x, q x ∉ (σ.ker.comap i).support) :
    ∃ (Q : Spec (.of (PowerSeries K)) ⟶ X) (d : Q.ker.IsEffectiveCartier) (W : X.Opens),
      Q ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _ ∧
      IsAffineOpen W ∧ W ≤ U ∧ ⊤ ≤ σ ⁻¹ᵁ W ∧
      Nonempty (LineFrame (withPole d).obj W) ∧ q.ker.IsEffectiveCartier ∧
      Nonempty ((pullback i).obj (withPole d).obj ⊗ q.ker.sheaf ≅ 𝟙_ C.Modules) := by
  have h : (q ≫ i) ≫ (X ↘ Spec (.of (PowerSeries K))) = origin K := by
    rw [Category.assoc,a.w,← Category.assoc,hq,Category.id_comp]
  obtain ⟨Q,t,b,d⟩ := smooth_lift (q ≫ i) h U u
  obtain ⟨p,hp,e,c⟩ := pullback_mark i a Q t
  have pe : p = q := a.hom_ext (e.trans b) (hp.trans hq.symm)
  subst p
  have v : q.ker.IsEffectiveCartier := by
    rw [c]
    exact (d.comap_of_isPullback a).isEffectiveCartier
  have r : (origin K ≫ σ) (IsLocalRing.closedPoint K) ≠
      (origin K ≫ Q) (IsLocalRing.closedPoint K) := by
    rw [b]
    intro f
    apply ne (IsLocalRing.closedPoint K)
    rw [support_comap]
    change (q ≫ i) (IsLocalRing.closedPoint K) ∈ (σ.ker.support : Set X)
    rw [← f,σ.support_ker]
    exact subset_closure (Set.mem_range_self _)
  obtain ⟨W,w,k,l,_,o⟩ := avoid_section sσ Q t d.isEffectiveCartier r inside
  exact ⟨Q,_,W,t,w,k,l,o,v,closed_duality d.isEffectiveCartier v c.symm⟩
end

section
/-! I, §8.1. The symmetric transition restricts to the smaller marked chart. -/
variable {W : X.Opens} {D : Frame M U (Fin (m+1))} {B : Frame M W (Fin (m+1))}
    {L : ModuleCat.{u} Γ(X,U)} {N : ModuleCat.{u} Γ(X,W)}
    {P Q : Module.Basis Bool Γ(X,U) L} {P' Q' : Module.Basis Bool Γ(X,W) N}

theorem restrict_change (j : W ⟶ U) (h : ∀ r, shrink M j (D r) = B r)
    (f : L →ₛₗ[baseMap j] N) (p : ∀ i, f (P i) = P' i) (q : ∀ i, f (Q i) = Q' i)
    (r : Fin (m+1)) : shrink M j (reframe D P Q r) = reframe B P' Q' r := by
  have eq (s : Γ(M,U)) :
      (reframe B P' Q').equivFun (shrink M j s) =
        baseMap j ∘ (reframe D P Q).equivFun s := by
    simp only [reframe,Module.Basis.equivFun_ofEquivFun,LinearEquiv.trans_apply]
    have a := semilinear_coordinates (shrink M j) D B h s
    rw [a]
    exact transition_natural f q p (D.equivFun s)
  apply (reframe B P' Q').equivFun.injective
  refine (eq (reframe D P Q r)).trans ?_
  funext i
  refine (congrArg (baseMap j) ((reframe D P Q).equivFun_self r i)).trans
    (Eq.trans ?_ ((reframe B P' Q').equivFun_self r i).symm)
  split <;> simp
end

section
/-! I, §8.1. Shrink the marked chart without changing the branch bases or equation of the auxiliary point. -/
variable {W : X.Opens} {D : Frame M U (Fin (m+1))} {B : Frame M W (Fin (m+1))}
open Pole
variable [X.Over (Spec (.of K))] {z : Fin 3 → K} {E : ℤ} {H : Pole.Branches}
    {I J : X.IdealSheafData} {u : IsAffineOpen U} {t : K}

theorem restrict_data (Z : Marked D u I z H E) (base : OverField Z)
    (x : Z.ends.x ∉ J.support) (y : Z.ends.y ∉ J.support)
    (eq : J.ideal ⟨Z.O,Z.ends.aff⟩ = Ideal.span {factor Z.α t})
    (j : W ⟶ U) (w : IsAffineOpen W) (h : ∀ r, shrink M j (D r) = B r) :
    ∃ A : Marked B w I z H E, OverField A ∧ A.ends.x ∉ J.support ∧ A.ends.y ∉ J.support ∧
      J.ideal ⟨A.O,A.ends.aff⟩ = Ideal.span {factor A.α t} := by
  obtain ⟨N,P,Q,f,p,q⟩ := extend_pair (baseMap j) Z.P Z.Q
  have r (a) : shrink M (j ≫ Z.j) (Z.F a) = reframe B P Q a :=
    (nested M (Z.F a) Z.j j (j ≫ Z.j)).symm.trans
      ((congrArg (shrink M j) (Z.changes a)).trans (restrict_change j h f p q a))
  exact ⟨⟨Z.O,j ≫ Z.j,Z.α,Z.F,Z.ends,Z.center,N,P,Q,r,
    change_congruence f p q (I.map_ideal' (U:=⟨W,w⟩) (V:=⟨U,u⟩) j.op) Z.direction⟩,
    base,x,y,eq⟩
end

section
/-! I, §8.1. Simultaneous marked data for the two tests with no second geometric input. -/
variable {Y C : Scheme.{u}} {V : X.Modules} {g : Y ⟶ X} {i : C ⟶ X}
    [X.Over (Spec (.of (PowerSeries K)))]
    [SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of (PowerSeries K))))]
    [C.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    [V.IsFinitePresentation]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (a : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (b : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    {σ : Spec (.of (PowerSeries K)) ⟶ X} (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
    (inside : ⊤ ≤ σ ⁻¹ᵁ U)
open Pole
variable [IsIntegral C] {z : Fin 3 → K}
include a b sσ inside
variable {Z' : Scheme.{u}} {F : Type u} [Field F] [Algebra L F] [Z'.Over (Spec (.of F))]
    (π : Z' ⟶ Y) (G : IsPullback π (Z' ↘ Spec (.of F)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L F))))
    [IsSeparated (Z' ↘ Spec (.of F))] [SmoothOfRelativeDimension 1 (Z' ↘ Spec (.of F))]
    {H : Pole.Branches} {E : ℤ}
include G

set_option maxRecDepth 4500 in
theorem prepare [Infinite K] (D : RelativeFrame g i V U m)
    (Z : Marked D.closed D.sp (σ.ker.comap i) z H E) (base : OverField Z) :
    σ.ker.IsEffectiveCartier ∧
    ∃ (W : X.Opens) (j : W ⟶ U) (B : RelativeFrame g i V W m)
      (A : Marked B.closed B.sp (σ.ker.comap i) z H E)
      (J : C.IdealSheafData) (t : K) (T : InvertibleSheaf X)
      (r : Spec (.of F) ⟶ Z') (cr : r.ker.IsEffectiveCartier),
      ⊤ ≤ σ ⁻¹ᵁ W ∧ (∃ x, σ.ker.ideal ⟨W,B.aff⟩ = Ideal.span {x}) ∧
      (∀ l, shrink ((pullback g).obj V) (subchart g j) (D.generic l) = B.generic l) ∧
      OverField A ∧ J.IsEffectiveCartier ∧ A.ends.x ∉ J.support ∧ A.ends.y ∉ J.support ∧
      J.ideal ⟨A.O,A.ends.aff⟩ = Ideal.span {factor A.α t} ∧
      Nonempty (LineFrame T.obj W) ∧
      Nonempty ((pullback i).obj T.obj ⊗ J.sheaf ≅ 𝟙_ C.Modules) ∧
      r ≫ (Z' ↘ Spec (.of F)) = 𝟙 _ ∧
      Nonempty ((lineOn π (lineOn g T)).obj ≅ (withPole cr).obj) := by
  have : IsAffine U.toScheme := D.aff
  have : IsSeparated (C ↘ Spec (.of K)) := MorphismProperty.of_isPullback a inferInstance
  obtain ⟨y,u,s⟩ := closed_mark a sσ inside
  obtain ⟨q,hq,u₀,x₁,x₂,ne,t,eq⟩ := choose_ordinary Z base u s
  have := q.isClosedImmersion_of_comp_eq_id hq
  obtain ⟨Q,d,O,l,_,w,o,⟨f⟩,cq,dual⟩ := extra_section a sσ inside q hq u₀ ne
  obtain ⟨r,cr,hr,_,_,ge⟩ := geometric_pole b G Q l d
  obtain ⟨cart,W,k,p,x,ht⟩ := principal_mark sσ inside o
  let j : W.val ⟶ U := homOfLE (k.trans w)
  have : IsAffineHom i := MorphismProperty.of_isPullback a.flip inferInstance
  have : IsAffineHom g := MorphismProperty.of_isPullback b.flip inferInstance
  obtain ⟨B,_,gy,sy⟩ := D.subopen j W.property (W.property.preimage g) (W.property.preimage i)
  obtain ⟨A,sc,a₁,a₂,e⟩ := restrict_data Z base x₁ x₂ eq (subchart i j) B.sp sy
  exact ⟨cart,W.val,j,B,A,q.ker,t,withPole d,r,cr,p,⟨x,ht⟩,gy,sc,cq,a₁,a₂,e,
    ⟨f.restrict (homOfLE k)⟩,dual,hr,ge⟩
end

end
end EPI.FastChain.AddPoint
