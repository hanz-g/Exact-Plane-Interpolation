import EPIPaperICommonSpecializationOneAffineTest

/-! I, §7.5. A rescaled basis mapping to the normalized frame forces the comparison to be monic. No separate matching test is needed at the nodes. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwistedNode
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens} {x : X}

section
/-! A semilinear map taking rescaled standard vectors to a basis detects all coefficients whenever the scalar map is injective. The scaling factors become units automatically. -/
variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [AddCommGroup A] [Module S A]
    {B : Module.Basis ι S A} {D : ι → R} {g : (ι → R) →ₛₗ[f] A}

omit [Fintype ι] in
theorem multiple_single_one (a : R) (i : ι) :
    a • Pi.single i (1:R) = Pi.single i a := by
  funext k
  by_cases p : k = i
  · subst k
    simp
  simp [Pi.single_eq_of_ne p]

omit [Fintype ι] in
theorem scaled_units (h : ∀ i, g (Pi.single i (D i)) = B i) (i : ι) :
    IsUnit (f (D i)) := by
  have p : D i • Pi.single i (1:R) = Pi.single i (D i) := by
    exact multiple_single_one _ _
  have q := h i
  rw [← p,map_smulₛₗ] at q
  apply IsUnit.of_mul_eq_one _ (b:=B.repr (g (Pi.single i 1)) i)
  rw [← smul_eq_mul,← Finsupp.smul_apply,← B.repr.map_smul,q,B.repr_self,Finsupp.single_eq_same]

theorem scaled_injective (j : Function.Injective f) (h : ∀ i, g (Pi.single i (D i)) = B i) :
    Function.Injective g := by
  let u : ι → Sˣ := fun i => (scaled_units h i).unit
  have e (i : ι) : g (Pi.single i 1) = (u i)⁻¹ • B i := by
    rw [eq_inv_smul_iff]
    change f (D i) • g (Pi.single i 1) = _
    rw [← map_smulₛₗ,multiple_single_one,h]
  rw [injective_iff_map_eq_zero]
  intro x b
  have z : x = ∑ i, x i • Pi.single i (1:R) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single i,Pi.single_eq_same,mul_one]
    · intro k _ hk
      rw [Pi.single_eq_of_ne (Ne.symm hk),mul_zero]
    · simp
  have w : (∑ i, f (x i) • ((u i)⁻¹ • B i)) = 0 := by
    simpa only [_root_.map_sum,map_smulₛₗ,e] using (congrArg g z.symm).trans b
  have l := B.linearIndependent.units_smul (fun i => (u i)⁻¹)
  funext i
  apply j
  rw [Pi.zero_apply,_root_.map_zero]
  exact Fintype.linearIndependent_iff.mp l (fun i => f (x i)) w i
end

section
/-! On the normalization isomorphism locus the scaled marked basis supplies the affine test. No compatibility of the map with the completed branch readings is required. -/
open EPI.FastChain.LineCover TauCeti TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
attribute [local instance] openAlgebra
variable {Y : Scheme.{u}} {O : Y.Opens} {P : Y.Modules} {ν : Y ⟶ X}
    {ρ : M ⟶ (pushforward ν).obj P} {K : Type u} [Field K]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Y.Over (Spec (.of K))]
    {A : AffineFrame K ι P O} {j : ν ⁻¹ᵁ U ⟶ O}
    {L : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj M}
    {φ : Polynomial K →+* Γ(X,U)} {D : ι → Γ(X,U)}
    [P.IsQuasicoherent] [IsIso (ν ∣_ U)]

theorem marked_map_injective (r : ScaledBasis ρ j A L φ D) (a : IsAffineOpen O)
    (h : IsAffineOpen U) : Function.Injective (ρ.app U) := by
  have : IsAffine U.toScheme := h
  have b : IsAffineOpen (ν ⁻¹ᵁ U) := IsAffine.of_isIso (ν ∣_ U)
  obtain ⟨B,e⟩ := frame_subopen j a b A.basis
  let g := (onImage ρ U).comp L.toLinearMap
  have inj : Function.Injective g :=
    scaled_injective (B:=B) (D:=D) (functions_on_iso ν (le_refl U)).1
      (fun i => (r.vectors i).trans (e i))
  intro s t w
  obtain ⟨x,rfl⟩ := L.surjective s
  obtain ⟨y,rfl⟩ := L.surjective t
  exact congrArg L (inj (show g x = g y from w))

theorem marked_map_mono [IsIntegral X] [IsLocallyNoetherian X] [M.IsFinitePresentation]
    [QuasiCompact ν] [QuasiSeparated ν]
    {S : Set X} (d : S.Finite) (c : ∀ x ∈ S, IsClosed ({x} : Set X))
    (w : ∀ x ∈ S, NodeAt M x K)
    (t : ∀ x ∉ S, Module.IsTorsionFree (X.presheaf.stalk x) (M.presheaf.stalk x))
    (r : ScaledBasis ρ j A L φ D) (a : IsAffineOpen O)
    (h : IsAffineOpen U) (u : Nonempty U) : Mono ρ :=
  mono_by_affine_frame ρ d c w t h u (marked_map_injective r a h)
end

end
end EPI.FastChain.Specialization
