import EPIPaperICommonLineCoverCoherentTensor

/-! I, §8.1. One actual point on the normalization supplies the new diagonal degrees and the marked comparison with exactly the same clearing factors up to one unit. -/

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
variable {X Y : Scheme.{u}} {U : X.Opens} {O : Y.Opens} {F T : X.Modules} {M : Y.Modules}
    {ι : Type} {K : Type u} [Field K] {ν : Y ⟶ X} {ρ : F ⟶ (pushforward ν).obj M}
attribute [local instance] openAlgebra

section
/-! On the marked open the tensor factor changes all rescaled vectors by a single unit, even if its chosen frame is unrelated to the marked one. -/
variable [Y.Over (Spec (.of K))] [DecidableEq ι]
    {A : AffineFrame K ι M O} {j : ν ⁻¹ᵁ U ⟶ O}
    {L : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj F}
    {φ : Polynomial K →+* Γ(X,U)} {D : ι → Γ(X,U)}

theorem ScaledBasis.tensor_by (h : ScaledBasis ρ j A L φ D)
    (e : LineFrame T U) (f : LineFrame ((pullback ν).obj T) O)
    (v : Γ(X,U)) (hv : shrink ((pullback ν).obj T) j f.section₀ =
      (ν.app U) v • ν.pullbackSections T U e.section₀) :
    ScaledBasis (tensorImage ρ T) j (A.tensor f) (L.trans (tensorSections F e)) φ
      (fun i => v * D i) := by
  refine ⟨h.parameter,fun i => ?_⟩
  have k : Pi.single i (v * D i) = v • Pi.single i (D i) := by
    funext p
    by_cases r : p = i
    · subst p; simp
    simp [r]
  rw [k,LinearEquiv.map_smul,AffineFrame.tensor_shrink,hv]
  erw [tmulRight_smul M (L:=(pullback ν).obj T) (U:=ν ⁻¹ᵁ U),map_smulₛₗ]
  erw [LinearEquiv.trans_apply,tensorSections_apply,tensorImage_apply,h.vectors]
  rfl

theorem ScaledBasis.tensor (h : ScaledBasis ρ j A L φ D)
    (e : LineFrame T U) (f : LineFrame ((pullback ν).obj T) O)
    (bij : Function.Bijective (ν.app U)) :
    ∃ v : Γ(X,U)ˣ, ScaledBasis (tensorImage ρ T) j (A.tensor f) (L.trans (tensorSections F e)) φ
      (fun i => (v:Γ(X,U)) * D i) := by
  obtain ⟨a,b,k⟩ := (f.restrict j).change_unit (e.onPreimage ν)
  let u := RingEquiv.ofBijective (ν.app U).hom bij
  obtain ⟨v,hv⟩ := b.map u.symm
  refine ⟨v,h.tensor_by e f v ?_⟩
  have r : ν.app U v = a := (congrArg u hv).trans (u.apply_symm_apply _)
  rw [r]
  exact k
end

section
/-! Transport at the source of the direct image along the pullback-tensor comparison. Matching the finite list of vectors suffices. -/
variable [Y.Over (Spec (.of K))] [DecidableEq ι]
    {A : AffineFrame K ι M O} {j : ν ⁻¹ᵁ U ⟶ O}
    {L : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj F}
    {φ : Polynomial K →+* Γ(X,U)} {D : ι → Γ(X,U)}
variable {G : X.Modules}

theorem ScaledBasis.along (h : ScaledBasis ρ j A L φ D)
    (p : G ⟶ F) {L' : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj G}
    (e : ∀ u, p.app U (L' u) = L u) :
    ScaledBasis (p ≫ ρ) j A L' φ D :=
  ⟨h.parameter,fun i => (congrArg (onImage ρ U) (e _)).trans (h.vectors i)⟩

theorem ScaledBasis.with_common_factor {u : Γ(X,U)ˣ}
    (h : ScaledBasis ρ j A L φ (fun i => (u:Γ(X,U)) * D i))
    (e : LineFrame T U) (f : LineFrame ((pullback ν).obj T) O)
    (bij : Function.Bijective (ν.app U))
    (p : G ⟶ F ⊗ T) {L' : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj G}
    (k : ∀ x, p.app U (L' x) = tmulRight F e.section₀ (L x)) :
    ∃ a : Γ(X,U)ˣ, ScaledBasis (p ≫ tensorImage ρ T) j (A.tensor f) L' φ
      (fun i => (a:Γ(X,U)) * D i) := by
  obtain ⟨v,r⟩ := h.tensor e f bij
  refine ⟨v*u,?_⟩
  simp only [Units.val_mul,mul_assoc]
  exact r.along p k
end

section
/-! Compare sections when the pulled-back line on the normalization is only identified up to isomorphism with the chosen Cartier twist. -/
variable [Y.Over (Spec (.of K))] [DecidableEq ι]
    {A : AffineFrame K ι M O} {j : ν ⁻¹ᵁ U ⟶ O}
    {L : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj F}
    {φ : Polynomial K →+* Γ(X,U)} {D : ι → Γ(X,U)}
variable {S : Y.Modules}

theorem ScaledBasis.change_line {ρ' : F ⟶ (pushforward ν).obj (M ⊗ S)}
    {e : LineFrame S O} (h : ScaledBasis ρ' j (A.tensor e) L φ D)
    {S' : Y.Modules} (p : S ≅ S') :
    ScaledBasis (ρ' ≫ (pushforward ν).map (M ◁ p.hom)) j (A.tensor (e.via p)) L φ D := by
  refine ⟨h.parameter,fun i => ?_⟩
  change (M ◁ p.hom).app (ν ⁻¹ᵁ U) (onImage ρ' U (L (Pi.single i (D i)))) = _
  rw [h.vectors]
  refine ((M ◁ p.hom).naturality_apply j _).trans ?_
  refine congrArg ((M ⊗ S').presheaf.map j.op) ?_
  rw [AffineFrame.tensor_basis,AffineFrame.tensor_basis]
  exact whiskerLeft_app_tmulRight _ _ _ _
end

section
/-! The comparison for the upper test constructed from the lower one. It is still monic when the marked source is identified with the twist. -/
variable [Y.Over (Spec (.of K))] [DecidableEq ι]
    {A : AffineFrame K ι M O} {j : ν ⁻¹ᵁ U ⟶ O}
    {L : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj F}
    {φ : Polynomial K →+* Γ(X,U)} {D : ι → Γ(X,U)}
variable {S : Y.Modules}
variable {G : X.Modules}

theorem lineFrame_ext {l l' : LineFrame S O} (h : l.section₀ = l'.section₀) : l = l' := by
  cases l
  cases l'
  cases h
  rfl

def through_twist (ρ : F ⟶ (pushforward ν).obj M)
    (p : G ⟶ F ⊗ T) (δ : (pullback ν).obj T ≅ S) :
    G ⟶ (pushforward ν).obj (M ⊗ S) :=
  (p ≫ tensorImage ρ T) ≫ (pushforward ν).map (M ◁ δ.hom)

theorem through_twist_mono (ρ : F ⟶ (pushforward ν).obj M) [Mono ρ] (T₀ : InvertibleSheaf X)
    (p : G ⟶ F ⊗ T₀.obj) [Mono p] (δ : (pullback ν).obj T₀.obj ≅ S) :
    Mono (through_twist ρ p δ) := by
  have := tensorImage_mono ρ T₀
  unfold through_twist
  infer_instance

theorem ScaledBasis.normalized_twist {u : Γ(X,U)ˣ}
    (h : ScaledBasis ρ j A L φ (fun i => (u:Γ(X,U)) * D i))
    (e : LineFrame T U) (f : LineFrame S O)
    (bij : Function.Bijective (ν.app U))
    (p : G ⟶ F ⊗ T) {L' : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj G}
    (k : ∀ x, p.app U (L' x) = tmulRight F e.section₀ (L x))
    (δ : (pullback ν).obj T ≅ S) :
    ∃ a : Γ(X,U)ˣ, ScaledBasis (through_twist ρ p δ) j (A.tensor f) L' φ
      (fun i => (a:Γ(X,U)) * D i) := by
  obtain ⟨v,r⟩ := h.with_common_factor e (f.via δ.symm) bij p k
  have y : (f.via δ.symm).via δ = f := by
    have z : ((f.via δ.symm).via δ).section₀ = f.section₀ := by
      change (δ.inv ≫ δ.hom).app O f.section₀ = _
      rw [Iso.inv_hom_id]; rfl
    exact (lineFrame_ext z)
  have w := r.change_line δ
  rw [y] at w
  exact ⟨v,w⟩
end

section
/-! Simultaneous transport of both the signed transitions and the rescaled vectors in the marked frame for an actual point Q. -/
open EqualRay
variable {O' : Y.Opens} [Y.Over (Spec (.of K))]
    [IsDomain Γ(Y,O ⊓ O')] {q : Spec (.of K) ⟶ Y} [QuasiCompact q]
    {d₀ n : ℕ} {t : EPI.Moment.Rotation.Model d₀ n} {E : ℤ}
    {A : AffineFrame K (Fin t.a) M O} {B : AffineFrame K (Fin t.a) M O'}
    {j : ν ⁻¹ᵁ U ⟶ O}
    {L : (Fin t.a → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj F}
    {φ : Polynomial K →+* Γ(X,U)} {D : Fin t.a → Γ(X,U)} {G : X.Modules}

theorem Diagonal.special_point {u : Γ(X,U)ˣ}
    (h : Diagonal A B (orderDegree t E))
    (r : ScaledBasis ρ j A L φ (fun i => (u:Γ(X,U)) * D i))
    (bij : Function.Bijective (ν.app U))
    (a : IsAffineOpen O) (b : IsAffineOpen O')
    (hq : q ≫ (Y ↘ Spec (.of K)) = 𝟙 _) (c : q.ker.IsEffectiveCartier)
    (v : ⊤ ≤ q ⁻¹ᵁ O) (w : ⊤ ≤ q ⁻¹ᵁ O')
    (e : LineFrame T U) (p : G ⟶ F ⊗ T)
    {L' : (Fin t.a → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj G}
    (k : ∀ x, p.app U (L' x) = tmulRight F e.section₀ (L x))
    (δ : (pullback ν).obj T ≅ (withPole c).obj) :
    ∃ (l : LineFrame (withPole c).obj O) (l' : LineFrame (withPole c).obj O') (u' : Γ(X,U)ˣ),
      Diagonal (A.tensor l) (B.tensor l') (orderDegree t (E+1)) ∧
      ScaledBasis (through_twist ρ p δ) j (A.tensor l) L' φ
        (fun i => (u':Γ(X,U)) * D i) := by
  obtain ⟨l,l',_,h'⟩ := h.raise_degree a b hq c v w
  obtain ⟨u',s⟩ := r.normalized_twist e l bij p k δ
  exact ⟨l,l',u',h',s⟩
end

end
end EPI.FastChain.LineCover
