import EPIPaperICommonLineCoverRestrictSpecial

/-! I, §7.5. Transport one equation through the normalization and preserve the regular parameter after shrinking the marked chart. -/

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

section
/-! Recover the nonempty special chart from the total section and the Cartesian square, and restrict the parameter through the normalization. -/
open Scheme.IdealSheafData EqualRay
variable {k : Type u} [Field k] [X.Over (Spec (.of (PowerSeries k)))]
    [IsSeparated (X ↘ Spec (.of (PowerSeries k)))] [C.Over (Spec (.of k))]
    {σ : Spec (.of (PowerSeries k)) ⟶ X}
    {Z : Scheme.{u}} [IsIntegral Z] {ν : Z ⟶ C} [IsIso (ν ∣_ (i ⁻¹ᵁ U))]
    {φ : Polynomial k →+* Γ(C,i ⁻¹ᵁ U)}
    (a : IsPullback i (C ↘ Spec (.of k))
      (X ↘ Spec (.of (PowerSeries k))) (origin k))
    (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries k))) = 𝟙 _)
include a sσ

theorem mark_subchart (ν : Z ⟶ C) [IsIso (ν ∣_ (i ⁻¹ᵁ U))]
    (f : O ⟶ U) (o : ⊤ ≤ σ ⁻¹ᵁ O)
    (h : IsAffineOpen (i ⁻¹ᵁ U)) (b : IsAffineOpen (i ⁻¹ᵁ O))
    (hx : φ Polynomial.X ≠ 0)
    (he : (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,h⟩ = Ideal.span {φ Polynomial.X}) :
    IsDomain Γ(C,i ⁻¹ᵁ O) ∧ baseMap (subchart i f) (φ Polynomial.X) ≠ 0 ∧
      ¬ IsUnit (baseMap (subchart i f) (φ Polynomial.X)) ∧
      (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ O,b⟩ =
        Ideal.span {baseMap (subchart i f) (φ Polynomial.X)} := by
  obtain ⟨p,_,w,r⟩ := pullback_mark i a σ sσ
  let x := IsLocalRing.closedPoint k
  have y : p x ∈ i ⁻¹ᵁ O := by
    change (p ≫ i) x ∈ O
    rw [w]
    exact o (Set.mem_univ _)
  have l : p x ∈ (σ.ker.comap i).support := by
    rw [←r]
    change p x ∈ (p.ker.support : Set C)
    rw [Scheme.Hom.support_ker]
    exact subset_closure (Set.mem_range_self x)
  exact shrink_parameter ν (subchart i f) h b hx he y l
end

section
/-! Read the ideal of an arbitrary composite through the isomorphism locus by restricting the ideal upstairs. -/
open Scheme.IdealSheafData
attribute [local instance] openAlgebra

theorem composite_equation (g : Y ⟶ X) [IsIso (g ∣_ U)] (h : IsAffineOpen U)
    (p : C ⟶ Y) [QuasiCompact p] [QuasiCompact (p ≫ g)]
    (k : IsAffineOpen (g ⁻¹ᵁ U)) {r : Γ(X,U)}
    (e : p.ker.ideal ⟨g ⁻¹ᵁ U,k⟩ = Ideal.span {g.app U r}) :
    (p ≫ g).ker.ideal ⟨U,h⟩ = Ideal.span {r} := by
  let l : Γ(X,U) ≃+* Γ(Y,g ⁻¹ᵁ U) :=
    RingEquiv.ofBijective (g.app U).hom (functions_on_iso g (le_refl U))
  ext x
  have b : x ∈ (p ≫ g).ker.ideal ⟨U,h⟩ ↔ l x ∈ p.ker.ideal ⟨g ⁻¹ᵁ U,k⟩ := by
    rw [Scheme.Hom.ker_apply,Scheme.Hom.ker_apply,RingHom.mem_ker,RingHom.mem_ker]
    rfl
  rw [b,e,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  exact map_dvd_iff l
end

end
end EPI.FastChain.LineCover
