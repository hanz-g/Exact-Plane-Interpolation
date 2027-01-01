import EPIPaperICommonAddPointPrepare

/-! I, §§7–8. One degeneration implies the pair of upper bounds on a prescribed smooth curve. Only an upper estimate on the flagged limit is used. -/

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
/-! I, §§7–8. Apply the same clearing operation to either marked chart. -/
open Pole
variable {z : Fin 3 → K} {H : Pole.Branches} {E : ℤ}

theorem smooth_on {W : X.Opens} (j : W ⟶ U) {Y : Scheme.{u}} (f : X ⟶ Y)
    [SmoothOfRelativeDimension 1 (U.ι ≫ f)] : SmoothOfRelativeDimension 1 (W.ι ≫ f) := by
  rw [← X.homOfLE_ι j.le,Category.assoc]
  exact smoothOfRelativeDimension_comp (n:=0) (m:=1) _ _

def Clears (z : Fin 3 → K) (m n : ℕ) (H : Pole.Branches) (E : ℤ)
    (poles : (ℕ → Polynomial K) → Prop) : Prop :=
  ∀ {C : Scheme.{u}} {W : C.Opens} {L : C.Modules} {N : ModuleCat.{u} Γ(C,W)}
    {P Q : Module.Basis Bool Γ(C,W) N} {ψ : OpenLine z →+* Γ(C,W)}
    (D : Frame L W (Fin (m+1))),
    OnBranches D P Q ψ n H E →
    ∃ c, ∀ s : Γ(L,⊤), ∃ p, poles p ∧ displays D P Q (coordinate ψ) c s p

theorem clears_equal {d r : ℕ} {t : EPI.Moment.Rotation.Model d r}
    {S : EqualRay.Subdivision t} (hz : Function.Injective z) :
    Clears z t.r.n t.a (longShort S) E (EqualRay.PoleBounds t z E) := by
  intro _ _ _ _ _ _ _ _ h
  exact h.homogeneous (Nat.sub_add_cancel (EqualRay.positive t)) hz

open EPI.Moment.Rotation.Wide in
theorem clears_varied {r : Series} {l₁ l₂ : ℕ} {J B : ℕ → ℕ → ℤ}
    (hz : Function.Injective z) (ends : Rounded r l₁ l₂ J B) (pos : 0 < r.a) :
    Clears z r.n r.a (paired r.n l₁ l₂ J B) E (FourBounds r z E) := by
  intro _ _ _ _ _ _ _ _ h
  exact h.varied ends (Nat.sub_add_cancel pos) hz
end

section
/-! I, §§7.5–8.1. Both bounds on the geometric generic fibre by first and second restriction. -/
variable {Y C : Scheme.{u}} {V : X.Modules} {g : Y ⟶ X} {i : C ⟶ X}
    [X.Over (Spec (.of (PowerSeries K)))]
    [SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of (PowerSeries K))))]
    [C.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    [V.IsFinitePresentation]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (a : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (b : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    {σ : Spec (.of (PowerSeries K)) ⟶ X} (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
    (inside : ⊤ ≤ σ ⁻¹ᵁ U) (cart : σ.ker.IsEffectiveCartier)
open Pole
variable [IsIntegral C] {z : Fin 3 → K}
include a b sσ inside cart
variable {Z' : Scheme.{u}} {F : Type u} [Field F] [Algebra L F] [Z'.Over (Spec (.of F))]
    (π : Z' ⟶ Y) (G : IsPullback π (Z' ↘ Spec (.of F)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L F))))
    {D' N M' : InvertibleSheaf Y} (R : EPI.ExtRow D'.obj N.obj) [R.E.IsQuasicoherent]
    {l₀ : LineFrame D'.obj (g ⁻¹ᵁ U)}
include G
variable {B : Type u} [AddCommGroup B] [Module K B] [Module.Finite K B]
  {H : Pole.Branches} {E : ℤ} {n : ℕ}
  {p₀ p₁ : (ℕ → Polynomial K) → Prop}
  {f : Fin (m+1) → B →ₗ[K] Polynomial K}
open EPI.Incidence.Coble.TwoWeights.Lift (together)

set_option maxRecDepth 6100 in
theorem on_chart (D : RelativeFrame g i V U m)
    {x : Γ(X,U)} (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (Z : Marked D.closed D.sp (σ.ker.comap i) z H E) (base : OverField Z)
    {J : C.IdealSheafData} {t : K}
    (d : J.IsEffectiveCartier) (q : Z.ends.x ∉ J.support) (r : Z.ends.y ∉ J.support)
    (eq : J.ideal ⟨Z.O,Z.ends.aff⟩ = Ideal.span {factor Z.α t})
    (A : InvertibleSheaf X) (eQ : LineFrame A.obj U)
    (p : (pullback i).obj A.obj ⊗ J.sheaf ≅ 𝟙_ C.Modules)
    (size : m+1 = n) (hw : Monotone w)
    (clear₀ : Clears z m n H E p₀) (clear₁ : Clears z m n H (E+1) p₁)
    (low : Lower K m w p₀) (read : SecondRank.Reads f w p₁)
    (δ : D'.obj ⊗ N.obj ≅ M'.obj) (T : InvertibleSheaf Y)
    (d₁ : Pair R.E (g ⁻¹ᵁ U)) (v : Adapted R.i R.p l₀ d₁)
    (l : LineFrame T.obj (g ⁻¹ᵁ U))
    (iso : (pullback g).obj V ≅ symPow R.E m ⊗ T.obj)
    (e : D.generic = binaryFrame D.gen d₁ l iso) :
    anyBound F (lineOn π M') ((σ.ker.comap g).comap π) w m (lineOn π T) 0 ∧
    anyBound F (lineOn π M') ((σ.ker.comap g).comap π) w m
      (lineOn π (T ⊗ lineOn g A)) (Module.finrank K B) := by
  obtain ⟨y,u,s⟩ := closed_mark a sσ inside
  have h : Nonempty (i ⁻¹ᵁ U) := ⟨⟨y,u⟩⟩
  have := special_noetherian a
  obtain ⟨hx,hu,he⟩ := Z.parameter u s
  constructor
  · obtain ⟨c,hp⟩ := clear₀ D.closed (Z.expansion size)
    exact first_bound a b sσ inside cart π G R D ht (Z.ends.detect h) low
      hx hu he Z.direction hp hw δ T d₁ v l iso e
  obtain ⟨h₁,c,hp⟩ := from_one i Z h d q r eq eQ p size (bounds:=p₁) (fun _ v => clear₁ _ v)
  have := twist_coherent V A
  exact geometric_upper a b sσ inside cart π G R (D.tensor eQ) ht h₁ read
    base.mark hx hu he Z.direction hp hw δ (T ⊗ lineOn g A)
    d₁ v (together l (eQ.onPreimage g)) (tensorPresentation iso A.obj)
    (D.generic_tensor iso d₁ l eQ e)
end

section
/-! I, §§7–8. From one unpointed degeneration to the two upper estimates, in the exact form needed on the smooth curve. -/
variable {Y C : Scheme.{u}} {V : X.Modules} {g : Y ⟶ X} {i : C ⟶ X}
    [X.Over (Spec (.of (PowerSeries K)))]
    [SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of (PowerSeries K))))]
    [C.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    [V.IsFinitePresentation]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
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
    {D' N M' : InvertibleSheaf Y} (R : EPI.ExtRow D'.obj N.obj) [R.E.IsQuasicoherent]
    {l₀ : LineFrame D'.obj (g ⁻¹ᵁ U)}
    [IsSeparated (Z' ↘ Spec (.of F))] [SmoothOfRelativeDimension 1 (Z' ↘ Spec (.of F))]
    {M₀ T₀ : InvertibleSheaf Z'} {I : Z'.IdealSheafData} {k : ℕ}
include G
variable {B : Type u} [AddCommGroup B] [Module K B] [Module.Finite K B]
  {H : Pole.Branches} {E : ℤ} {n : ℕ}
  {p₀ p₁ : (ℕ → Polynomial K) → Prop}
  {f : Fin (m+1) → B →ₗ[K] Polynomial K}
open EPI.Incidence.Coble.TwoWeights.Lift (together)

/-- The two bounds on the same smooth curve, for the same scalar twist
and with the second bound at an actual rational point. -/
def Upper (F : Type u) [Field F] {Y : Scheme.{u}} [Y.Over (Spec (.of F))]
    (A : InvertibleSheaf Y) (J : Y.IdealSheafData) (w : ℕ → ℕ) (n : ℕ)
    (T : InvertibleSheaf Y) (k : ℕ) : Prop :=
  anyBound F A J w (n-1) T 0 ∧
    ∃ (r : Spec (.of F) ⟶ Y) (c : r.ker.IsEffectiveCartier),
      r ≫ (Y ↘ Spec (.of F)) = 𝟙 _ ∧ poleBound F A J w n (withPole c ⊗ T) k

set_option maxRecDepth 6000 in
theorem upper [Infinite K] (D : RelativeFrame g i V U m)
    (Z : Marked D.closed D.sp (σ.ker.comap i) z H E) (base : OverField Z)
    (size : m+1 = n) (hw : Monotone w)
    (clear₀ : Clears z m n H E p₀) (clear₁ : Clears z m n H (E+1) p₁)
    (low : Lower K m w p₀) (read : SecondRank.Reads f w p₁)
    (dim : Module.finrank K B + k ≤ n)
    (δ : D'.obj ⊗ N.obj ≅ M'.obj) (T : InvertibleSheaf Y)
    (d₁ : Pair R.E (g ⁻¹ᵁ U)) (v : Adapted R.i R.p l₀ d₁)
    (l : LineFrame T.obj (g ⁻¹ᵁ U))
    (iso : (pullback g).obj V ≅ symPow R.E m ⊗ T.obj)
    (e : D.generic = binaryFrame D.gen d₁ l iso)
    (hm : (lineOn π M').obj ≅ M₀.obj) (htw : (lineOn π T).obj ≅ T₀.obj)
    (mark : (σ.ker.comap g).comap π = I) :
    Upper F M₀ I w n T₀ k := by
  obtain ⟨cart,W,j,D₂,A,J,t,LQ,r,cr,p,⟨x,ht⟩,gy,sc,cq,a₁,a₂,eq,⟨f₀⟩,⟨du⟩,hr,⟨qge⟩⟩ :=
    prepare a b sσ inside π G D Z base
  obtain ⟨d₂,v₂,e₂⟩ := D.generic_subchart D₂ j gy v l iso e
  have := smooth_on j (X ↘ Spec (.of (PowerSeries K)))
  obtain ⟨g₀,g₁⟩ := on_chart a b sσ p cart π G R D₂ ht A sc cq a₁ a₂ eq LQ f₀ du
    size hw clear₀ clear₁ low read δ T d₂ v₂ (l.restrict (subchart g j)) iso e₂
  subst I
  refine ⟨?_,r,cr,hr,_,dim,?_⟩
  · rw [← size,Nat.add_sub_cancel]
    exact via_isos g₀ hm htw
  rw [← size,Nat.add_sub_cancel]
  exact via_isos g₁ hm (raisedTwist π htw qge)
end

end
end EPI.FastChain.AddPoint
