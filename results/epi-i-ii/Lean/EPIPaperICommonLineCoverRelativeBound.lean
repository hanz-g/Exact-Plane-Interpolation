import EPIPaperICommonEqualChainCoarseMarked

/-! I, §§7–8. A coherent family with a single local frame and a monomorphism into the special normalization pushforward bounds every generic marked linear system. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X Y C : Scheme.{u}} {U : X.Opens} {V : X.Modules}
    {m : ℕ} {w : ℕ → ℕ} {g : Y ⟶ X} {i : C ⟶ X}

section
/-! A local frame for a coherent sheaf gives matching bases on both fibres of the marked open, without a splitting elsewhere. -/
structure RelativeFrame (g : Y ⟶ X) (i : C ⟶ X) (V : X.Modules) (U : X.Opens) (m : ℕ) where
  aff : IsAffineOpen U
  gen : IsAffineOpen (g ⁻¹ᵁ U)
  sp : IsAffineOpen (i ⁻¹ᵁ U)
  frame : Frame V U (Fin (m+1))
  generic : Frame ((pullback g).obj V) (g ⁻¹ᵁ U) (Fin (m+1))
  closed : Frame ((pullback i).obj V) (i ⁻¹ᵁ U) (Fin (m+1))
  lift_generic : ∀ j, sectionMap g V U (frame j) = generic j
  lift_closed : ∀ j, sectionMap i V U (frame j) = closed j

theorem relative_frame [V.IsQuasicoherent] [IsAffineHom g] [IsAffineHom i]
    (h : IsAffineOpen U) (D : Frame V U (Fin (m+1))) :
    ∃ A : RelativeFrame g i V U m, A.frame = D := by
  obtain ⟨c,hc⟩ := frame_fibre g h (h.preimage g) D
  obtain ⟨c₀,hc₀⟩ := frame_fibre i h (h.preimage i) D
  exact ⟨⟨h,h.preimage g,h.preimage i,D,c,c₀,hc,hc₀⟩,rfl⟩

namespace RelativeFrame

def Test (A : RelativeFrame g i V U m) (I : X.IdealSheafData) (w : ℕ → ℕ)
    (y : Γ((pullback g).obj V,⊤)) : Prop :=
  inFrame A.generic y ∈ flag ((I.comap g).ideal ⟨g ⁻¹ᵁ U,A.gen⟩) w m

def Reduction (A : RelativeFrame g i V U m) (I : X.IdealSheafData) (w : ℕ → ℕ)
    (z : Γ((pullback i).obj V,⊤)) : Prop :=
  inFrame A.closed z ∈ flag ((I.comap i).ideal ⟨i ⁻¹ᵁ U,A.sp⟩) w m

end RelativeFrame
end

section
/-! Control any generic system by a special-fibre subspace with the same marked orders. One shared frame suffices. -/
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    [C.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    [V.IsFinitePresentation]
    [Mono (V.globalSectionsSmul (baseRingToGlobalSections (PowerSeries K) X PowerSeries.X))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (a : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (b : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    {σ : Spec (.of (PowerSeries K)) ⟶ X} (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
    (inside : ⊤ ≤ σ ⁻¹ᵁ U) (cart : σ.ker.IsEffectiveCartier)
include a b sσ inside cart

set_option maxRecDepth 3800 in
theorem RelativeFrame.limit (D : RelativeFrame g i V U m)
    {x : Γ(X,U)} (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (P : Submodule L Γ((pullback g).obj V,⊤)) (hp : ∀ y ∈ P, D.Test σ.ker w y)
    {G : Type*} [AddCommGroup G] [Module K G]
    (Q : Submodule K G) [Module.Finite K Q]
    (f : Γ((pullback i).obj V,⊤) →ₗ[K] G) (hf : Function.Injective f)
    (hq : ∀ z, D.Reduction σ.ker w z → f z ∈ Q) :
    Module.Finite L P ∧ Module.finrank L P ≤ Module.finrank K Q := by
  refine Specialization.coherent_limit a V b P Q f hf ?_
  intro z hz
  apply hq
  exact specialize_orders g b σ sσ inside i D.aff D.gen D.sp cart ht D.frame D.generic D.closed
    D.lift_generic D.lift_closed z (hp _ hz)
end

section
/-! The normalized Taylor bound for every generic space satisfying the marked test. At the two singularities the total sheaf only needs a regular parameter action and the special sheaf an injection into the stated normalization pushforward. -/
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    [C.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    [V.IsFinitePresentation]
    [Mono (V.globalSectionsSmul (baseRingToGlobalSections (PowerSeries K) X PowerSeries.X))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (a : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (b : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    {σ : Spec (.of (PowerSeries K)) ⟶ X} (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
    (inside : ⊤ ≤ σ ⁻¹ᵁ U) (cart : σ.ker.IsEffectiveCartier)
include a b sσ inside cart
open EqualRay
variable {d n : ℕ} {t : EPI.Moment.Rotation.Model d n} {z : Fin 3 → K} {E : ℤ}
    {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {ν : Z ⟶ C} [ν.IsOver (Spec (.of K))]
    {M : Z.Modules} {O O' : Z.Opens} {ρ : (pullback i).obj V ⟶ (pushforward ν).obj M}
    [Mono ρ] {j : ν ⁻¹ᵁ (i ⁻¹ᵁ U) ⟶ O} {A : AffineFrame K (Fin t.a) M O}
    {B : AffineFrame K (Fin t.a) M O'} [IsDomain Γ(C,i ⁻¹ᵁ U)]
    {φ : Polynomial K →+* Γ(C,i ⁻¹ᵁ U)} {c : Γ(C,i ⁻¹ᵁ U)ˣ}
    {W : ModuleCat.{u} Γ(C,i ⁻¹ᵁ U)} {P Q : Module.Basis Bool Γ(C,i ⁻¹ᵁ U) W}

set_option maxRecDepth 4800 in
theorem RelativeFrame.normalized_bound (D : RelativeFrame g i V U t.r.n)
    {x : Γ(X,U)} (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (h : Diagonal A B (orderDegree t E))
    (r : ScaledBasis ρ j A (markedFrame t D.closed P Q) φ
      (fun k => (c:Γ(C,i ⁻¹ᵁ U)) * φ (EPI.Moment.Line.clear t.a t.P z k.val)))
    (hx : φ Polynomial.X ≠ 0) (hu : ¬ IsUnit (φ Polynomial.X))
    (he : (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩ = Ideal.span {φ Polynomial.X})
    (hd : Q.repr (P true - P false) true ∈ ((σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩)^3)
    (J : Submodule L Γ((pullback g).obj V,⊤)) (hJ : ∀ y ∈ J, D.Test σ.ker (weight t) y) :
    Module.Finite L J ∧ Module.finrank L J ≤ Module.finrank K (Space t z E) := by
  have := finite_sections h z
  rw [← sectionJets_dim (h:=h)]
  refine RelativeFrame.limit a b sσ inside cart D ht J hJ (sectionJets h z)
    (topLinear K ρ) (topLinear_injective K ρ) ?_
  intro s hs
  rw [he] at hd
  apply (image_flag_iff h r hx hu hd s).mpr
  unfold RelativeFrame.Reduction at hs
  rwa [he] at hs
end

end
end EPI.FastChain.LineCover
