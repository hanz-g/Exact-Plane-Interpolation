import EPIPaperICommonLineCoverRelativeBound
import EPIPaperICommonFibrePrimitiveChain

/-! I, §§7–8. Identify the generic coherent fibre with a twisted symmetric power. One equality of the adapted bases gives the bound for the whole marked subspace. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti EPI.NativeSymmetricLineSheaf
open scoped AlgebraicGeometry TensorProduct
universe u
variable {X Y C : Scheme.{u}} {U : X.Opens} {V : X.Modules}
    {m : ℕ} {w : ℕ → ℕ} {g : Y ⟶ X} {i : C ⟶ X}

section
/-! A frame on the generic coherent sheaf determined by a binary trivialization of its symmetric-power model. -/
variable {H T : X.Modules} [H.IsQuasicoherent]
    (h : IsAffineOpen U) (d : Pair H U) (l : LineFrame T U)
    (e : V ≅ symPow H m ⊗ T)

def binaryFrame : Frame V U (Fin (m+1)) :=
  let F : (Fin (m+1) → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj (symPow H m ⊗ T) :=
    localForm h d l m
  (Pi.basisFun Γ(X,U) (Fin (m+1))).map
    (F.trans ((sectionsFunctor U).mapIso e).toLinearEquiv.symm)

theorem binaryFrame_eq (s : Γ(V,⊤)) :
    inFrame (binaryFrame h d l e) s = coords h d l (e.hom.app ⊤ s) := by
  unfold inFrame binaryFrame coords
  rw [← Hom.naturality_apply]
  funext j
  erw [Module.Basis.equivFun_apply,Module.Basis.map_repr,Pi.basisFun_repr]

def globalEquiv (K : Type u) [Field K] [X.Over (Spec (.of K))]
    {T : X.Modules} (e : V ≅ T) : Γ(V,⊤) ≃ₗ[K] Γ(T,⊤) :=
  LinearEquiv.ofBijective (linear K e.hom)
    ((sectionsFunctor (⊤ : X.Opens)).mapIso e).toLinearEquiv.bijective
end

section
/-! Pull the entire marked subspace back through the generic comparison isomorphism. Its dimension is preserved. -/
variable {H T : X.Modules} [H.IsQuasicoherent]
    (h : IsAffineOpen U) (d : Pair H U) (l : LineFrame T U)
    (e : V ≅ symPow H m ⊗ T)
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
attribute [local instance] openAlgebra

def binarySystem (I : X.IdealSheafData) (w : ℕ → ℕ) : Submodule K Γ(V,⊤) :=
  (chartSpace K h d l I w m).map (globalEquiv K e).symm.toLinearMap

theorem binarySystem_dim (I : X.IdealSheafData) (w : ℕ → ℕ) :
    Module.finrank K (chartSpace K h d l I w m) =
      Module.finrank K (binarySystem h d l e K I w) :=
  ((globalEquiv K e).symm.submoduleMap (chartSpace K h d l I w m)).finrank_eq

theorem binarySystem_test {I : X.IdealSheafData} {s : Γ(V,⊤)}
    (hs : s ∈ binarySystem h d l e K I w) :
    inFrame (binaryFrame h d l e) s ∈ flag (I.ideal ⟨U,h⟩) w m := by
  obtain ⟨f,hf,rfl⟩ := hs
  rw [binaryFrame_eq]
  change coords h d l (globalEquiv K e ((globalEquiv K e).symm f)) ∈ _
  rw [LinearEquiv.apply_symm_apply]
  exact hf
end

section
/-! The entire weighted subspace of the generic twisted symmetric power satisfies the Taylor bound, with one comparison of local frames on each fibre. -/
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
attribute [local instance] openAlgebra
variable {H T : Y.Modules} [H.IsQuasicoherent]

set_option maxRecDepth 5000 in
theorem RelativeFrame.chart_bound (D : RelativeFrame g i V U t.r.n)
    {x : Γ(X,U)} (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (h : Diagonal A B (orderDegree t E))
    (r : ScaledBasis ρ j A (markedFrame t D.closed P Q) φ
      (fun k => (c:Γ(C,i ⁻¹ᵁ U)) * φ (EPI.Moment.Line.clear t.a t.P z k.val)))
    (hx : φ Polynomial.X ≠ 0) (hu : ¬ IsUnit (φ Polynomial.X))
    (he : (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩ = Ideal.span {φ Polynomial.X})
    (hd : Q.repr (P true - P false) true ∈ ((σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩)^3)
    (d₁ : Pair H (g ⁻¹ᵁ U)) (l : LineFrame T (g ⁻¹ᵁ U))
    (iso : (pullback g).obj V ≅ symPow H t.r.n ⊗ T)
    (e : D.generic = binaryFrame D.gen d₁ l iso) :
    Module.finrank L (chartSpace L D.gen d₁ l (σ.ker.comap g) (weight t) t.r.n) ≤
      Module.finrank K (Space t z E) := by
  rw [binarySystem_dim D.gen d₁ l iso L]
  refine (RelativeFrame.normalized_bound a b sσ inside cart D ht h r hx hu he hd
    (binarySystem D.gen d₁ l iso L (σ.ker.comap g) (weight t)) ?_).2
  intro s hs
  unfold RelativeFrame.Test
  rw [e]
  exact binarySystem_test D.gen d₁ l iso L hs
end

end
end EPI.FastChain.LineCover
