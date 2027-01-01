import EPIPaperICommonFibreConductorEntries

/-! I, §7.5. Under scalar descent at two nodes, lift vector sections uniquely in every affine finite frame. -/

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
/-! Scalar uniqueness in every coordinate supplies a unique vector preimage, over arbitrary commutative rings. -/
open Module

variable {R S M N ι : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Fintype ι]
  {φ : R →+* S} (F : M →ₛₗ[φ] N) (b : Basis ι R M) (c : Basis ι S N)

theorem vector_preimage (bc : ∀ j, F (b j) = c j) (w : N)
    (h : ∀ i, ∃! x : R, φ x = c.repr w i) :
    ∃! v : M, F v = w := by
  have hit (v : M) : F v = w ↔ ∀ i, φ (b.equivFun v i) = c.repr w i := by
    rw [← c.equivFun.injective.eq_iff,semilinear_coordinates F b c bc]
    exact funext_iff
  choose a ha using fun i => (h i).exists
  refine ⟨b.equivFun.symm a,(hit _).mpr ?_,?_⟩
  · rw [b.equivFun.apply_symm_apply]
    exact ha
  · intro v hv
    apply b.equivFun.injective
    rw [b.equivFun.apply_symm_apply]
    exact funext fun i => (h i).unique ((hit v).mp hv i) (ha i)
end

section
/-! An arbitrary affine frame pulls back to the same list of columns over every affine inverse image. -/
variable {ι : Type*}

set_option maxRecDepth 3000 in
theorem inverseImage_frame [V.IsQuasicoherent] (h : IsAffineOpen U)
    (k : IsAffineOpen (g ⁻¹ᵁ U)) (b : Module.Basis ι Γ(X,U) Γ(V,U)) :
    ∃ c : Module.Basis ι Γ(Y,g ⁻¹ᵁ U) Γ(lifted g V,g ⁻¹ᵁ U),
      ∀ i, sectionMap g V U (b i) = c i := by
  let D := g ⁻¹ᵁ U
  let W := lifted g V
  let : Algebra Γ(X,U) Γ(Y,D) := (g.app U).hom.toAlgebra
  let : Module Γ(X,U) Γ(W,D) := Module.compHom _ (algebraMap Γ(X,U) Γ(Y,D))
  have : IsScalarTower Γ(X,U) Γ(Y,D) Γ(W,D) := .of_algebraMap_smul fun _ _ => rfl
  let f : Γ(V,U) →ₗ[Γ(X,U)] Γ(W,D) :=
    { toFun := g.pullbackSections V U
      map_add' := map_add _
      map_smul' := (g.pullbackSections V U).map_smulₛₗ }
  have a : IsBaseChange Γ(Y,D) f := IsBaseChange.of_equiv
    (g.pullbackSectionsEquiv V h k) (g.pullbackSectionsEquiv_one_tmul V h k)
  exact ⟨a.basis b,fun i => (a.basis_apply b i).symm⟩
end

section
/-! Exactness for scalar functions gives unique descent of sections of an arbitrary trivialized vector bundle on an affine open. -/
variable {Z : Scheme.{u}} {ι : Type*} {g}

namespace NodePair
variable (s t : NodePair g Z)

def LocalLift (s t : NodePair g Z) (V : X.Modules) (U : X.Opens) : Prop :=
  ∀ w : Γ(back g V,U), (s.l.evaluate V).app U w = (s.r.evaluate V).app U w →
    (t.l.evaluate V).app U w = (t.r.evaluate V).app U w →
    ∃! v : Γ(V,U), (inclusion g V).app U v = w

set_option maxRecDepth 3500 in
theorem ScalarEqualizer.localLift [V.IsQuasicoherent] [Fintype ι]
    (a : s.ScalarEqualizer t U) (h : IsAffineOpen U) (k : IsAffineOpen (g ⁻¹ᵁ U))
    (hs : IsAffineOpen (s.x ⁻¹ᵁ U)) (ht : IsAffineOpen (t.x ⁻¹ᵁ U))
    (b : Module.Basis ι Γ(X,U) Γ(V,U)) :
    s.LocalLift t V U := by
  obtain ⟨c,bc⟩ := inverseImage_frame g h k b
  obtain ⟨d,bd⟩ := inverseImage_frame s.x h hs b
  obtain ⟨e,be⟩ := inverseImage_frame t.x h ht b
  intro w p q
  have l := (s.entry_iff b c d bc bd w).mp p
  have r := (t.entry_iff b c e bc be w).mp q
  exact vector_preimage (sectionMap g V U) b c bc w (fun i => a _ (l i) (r i))

end NodePair
end

section
/-! The same local condition gives injectivity on sections without any preliminary faithfulness assumption. -/
variable {Z : Scheme.{u}} {g}

namespace NodePair
variable (s t : NodePair g Z)

theorem inclusion_agrees (v : Γ(V,U)) :
    (s.l.evaluate V).app U ((inclusion g V).app U v) =
      (s.r.evaluate V).app U ((inclusion g V).app U v) :=
  (s.l.evaluate_section v).trans (s.r.evaluate_section v).symm

theorem LocalLift.injective (h : s.LocalLift t V U) :
    Function.Injective (fun v : Γ(V,U) => (inclusion g V).app U v) := by
  intro v w e
  exact (h _ (s.inclusion_agrees v) (t.inclusion_agrees v)).unique rfl e.symm

end NodePair
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
