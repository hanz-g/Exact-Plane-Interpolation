import EPIPaperICommonFibreWeightedJets

/-! I, §6. Carry the flag in a local moving basis and read the exact third-order direction on the central chart. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! Specialization of the coefficient flag in a local moving basis, independent of any global subline, without a monotonicity condition. -/
variable [V.IsQuasicoherent]
open scoped nonZeroDivisors
variable {A L : Type u} [CommRing A] [IsDomain A] [Field L]
  [Algebra A L] [IsFractionRing A L] [X.Over (Spec (.of A))] [Y.Over (Spec (.of L))]
  {t : Γ(X,U)} {w : ℕ → ℕ}
  (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of A))
    (Spec.map (CommRingCat.ofHom (algebraMap A L))))
variable [IsSeparated (X ↘ Spec (.of A))]
  (σ : Spec (.of A) ⟶ X) (sσ : σ ≫ (X ↘ Spec (.of A)) = 𝟙 _)
  (inside : ⊤ ≤ σ ⁻¹ᵁ U)
include sσ inside H

set_option maxRecDepth 3600 in
theorem specialize_chart {C : Scheme.{u}} (i : C ⟶ X)
    (h : IsAffineOpen U) (k : IsAffineOpen (g ⁻¹ᵁ U)) (k₀ : IsAffineOpen (i ⁻¹ᵁ U))
    (cart : σ.ker.IsEffectiveCartier) (ht : σ.ker.ideal ⟨U,h⟩ = Ideal.span {t})
    (b : Pair V U) (l : LineFrame T U)
    (c : Pair ((pullback g).obj V) (g ⁻¹ᵁ U))
    (c₀ : Pair ((pullback i).obj V) (i ⁻¹ᵁ U))
    (bc : ∀ j, sectionMap g V U (b j) = c j)
    (bc₀ : ∀ j, sectionMap i V U (b j) = c₀ j)
    (s : Γ(symPow V m ⊗ T,⊤))
    (v : coords k c (l.onPreimage g) (fibreSection g s) ∈
      flag ((σ.ker.comap g).ideal ⟨g ⁻¹ᵁ U,k⟩) w m) :
    coords k₀ c₀ (l.onPreimage i) (fibreSection i s) ∈
      flag ((σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,k₀⟩) w m := by
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id sσ
  rw [coords_fibre g h k b c bc,ideal_on_fibre g h k ht] at v
  rw [coords_fibre i h k₀ b c₀ bc₀]
  apply flag_on_fibre i h k₀
  apply descend_flag g H h (section_saturated σ sσ inside h cart ht)
  rw [ht,Ideal.map_span,Set.image_singleton]
  exact v
end

section
/-! A three-jet direction, a single generator of the marked ideal and local polynomial coordinates give the precise jet input of the central test. -/
variable {K : Type u} [Field K] [V.IsQuasicoherent] {w : ℕ → ℕ}
  {I : X.IdealSheafData} {p : ℕ → Polynomial K}

theorem mark_of_coords [IsDomain Γ(X,U)] (h : IsAffineOpen U)
    (B D : Pair V U) (l : LineFrame T U)
    (φ : Polynomial K →+* Γ(X,U)) (u : Γ(X,U)ˣ)
    (ht : φ Polynomial.X ≠ 0) (hn : ¬ IsUnit (φ Polynomial.X))
    (he : I.ideal ⟨U,h⟩ = Ideal.span {φ Polynomial.X})
    (dir : D.repr (B true - B false) true ∈ I.ideal ⟨U,h⟩ ^ 3)
    (s : Γ(symPow V m ⊗ T,⊤))
    (hs : coords h D l s ∈ flag (I.ideal ⟨U,h⟩) w m)
    (poly : ∀ j : Fin (m+1), coords h B l s j = (u : Γ(X,U)) * φ (p j.val)) :
    EPI.FastChain.AtMark.{u} m p w := by
  rw [he] at dir hs
  refine ⟨Γ(X,U),inferInstance,inferInstance,φ,(sectionsFunctor U).obj V,B,D,u,
    coords h D l s,ht,hn,dir,?_,hs⟩
  apply (frame V h l m).injective
  change localForm h B l m _ = localForm h D l m _
  rw [← funext poly]
  exact ((localForm h B l m).apply_symm_apply _).trans
    ((localForm h D l m).apply_symm_apply _).symm
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
