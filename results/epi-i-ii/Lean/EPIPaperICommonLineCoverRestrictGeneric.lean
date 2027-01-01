import EPIPaperICommonLineCoverRestrictRelative

/-! I, §7.5. The change of binary bases is natural, and the adapted generic presentation survives on any affine subchart. -/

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
/-! Changing between two binary frames commutes with every scalar extension. No injectivity is required of the coefficient map. -/
variable {R S A B : Type u} [CommRing R] [CommRing S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module S B] {φ : R →+* S}
    (f : A →ₛₗ[φ] B) {P Q : Module.Basis Bool R A} {P' Q' : Module.Basis Bool S B}

theorem write_natural (h : ∀ i, f (P i) = P' i) (x : Fin (m+1) → R) :
    homogeneousSubmoduleMapₛₗ f m (write P m x) = write P' m (φ ∘ x) := by
  apply Subtype.ext
  rw [map_val,h,h,write_val]

theorem transition_natural (p : ∀ i, f (P i) = P' i)
    (q : ∀ i, f (Q i) = Q' i) (x : Fin (m+1) → R) :
    (write Q' m).symm (write P' m (φ ∘ x)) = φ ∘ (write Q m).symm (write P m x) := by
  apply (write Q' m).injective
  rw [LinearEquiv.apply_symm_apply,←write_natural f p,←write_natural f q,
    LinearEquiv.apply_symm_apply]

theorem synthesize_natural [Fintype ι] {b : Module.Basis ι R A} {c : Module.Basis ι S B}
    (k : ∀ i, f (b i) = c i) (x : ι → R) :
    f (b.equivFun.symm x) = c.equivFun.symm (φ ∘ x) := by
  apply c.equivFun.injective
  rw [semilinear_coordinates _ _ _ k,LinearEquiv.apply_symm_apply]
  change φ ∘ b.equivFun (b.equivFun.symm x) = _
  rw [LinearEquiv.apply_symm_apply]
end

section
/-! The generic binary presentation with its adapted subline restricts inside any affine chart. -/
variable {H : X.Modules} [H.IsQuasicoherent]
    (j : O ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen O)
    (b : Pair H U) (c : Pair H O) (p : ∀ r, shrink H j (b r) = c r)
    (l : LineFrame T U)
include p

theorem restrict_form (x : Fin (m+1) → Γ(X,U)) :
    shrink (symPow H m ⊗ T) j (localForm h b l m x) =
      localForm k c (l.restrict j) m (baseMap j ∘ x) := by
  change _ = frame H k (l.restrict j) m (write c m _)
  rw [← write_natural _ p]
  exact restrict_frame j h k l m (write b m x)

theorem restrict_binary (η : V ≅ symPow H m ⊗ T)
    (C₀ : Frame V O (Fin (m+1)))
    (e : ∀ r, shrink V j (binaryFrame h b l η r) = C₀ r) :
    C₀ = binaryFrame k c (l.restrict j) η := by
  apply binaryFrame_test
  intro r
  have u : baseMap j ∘ Pi.basisFun Γ(X,U) (Fin (m+1)) r =
      Pi.basisFun Γ(X,O) (Fin (m+1)) r := by
    funext a
    by_cases z : a = r
    · subst a; simp
    simp [Pi.basisFun_apply,z]
  rw [←e]
  refine (η.hom.naturality_apply j _).trans ?_
  erw [binaryFrame_app]
  exact (restrict_form j h k b c p l _).trans (congrArg (localForm k c (l.restrict j) m) u)
end

section
/-! The upper and lower marked charts can be made smaller without losing a generic binary presentation. -/
variable {H B N : Y.Modules} [H.IsQuasicoherent] {J : B ⟶ H} {p : H ⟶ N}
    {b : Pair H (g ⁻¹ᵁ U)} {l₀ : LineFrame B (g ⁻¹ᵁ U)} {L : Y.Modules}

theorem RelativeFrame.generic_subchart (D : RelativeFrame g i V U m)
    (D' : RelativeFrame g i V O m) (j : O ⟶ U)
    (h : ∀ r, shrink ((pullback g).obj V) (subchart g j) (D.generic r) = D'.generic r)
    (a : Adapted J p l₀ b)
    (l : LineFrame L (g ⁻¹ᵁ U)) (η : (pullback g).obj V ≅ symPow H m ⊗ L)
    (e : D.generic = binaryFrame D.gen b l η) :
    ∃ c : Pair H (g ⁻¹ᵁ O), Adapted J p (l₀.restrict (subchart g j)) c ∧
      D'.generic = binaryFrame D'.gen c (l.restrict (subchart g j)) η := by
  obtain ⟨c,k⟩ := frame_subopen (subchart g j) D.gen D'.gen b
  refine ⟨c,restrict_adapted _ a k,restrict_binary _ D.gen D'.gen b c k l η D'.generic ?_⟩
  intro r
  rw [← e]
  exact h r
end

end
end EPI.FastChain.LineCover
