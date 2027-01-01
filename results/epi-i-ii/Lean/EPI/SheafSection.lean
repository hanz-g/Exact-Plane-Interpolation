import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! Passing from a coefficient theorem to the actual module of global
sections, with scalars restricted along the indicated ring homomorphism. -/
namespace EPI.SheafSection
open AlgebraicGeometry CategoryTheory Module
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
variable {X : Scheme} {A K : Type*} [CommRing A] [Field K] [Algebra K A]
  (J : X.IdealSheafData) (a : A →+* Γ(X, ⊤)) (I : Ideal A)

@[instance_reducible]
def scalars (K : Type*) [Field K] [Algebra K A] : Module K Γ(J.sheaf, ⊤) :=
  Module.compHom _ (a.comp (algebraMap K A))

variable (h : ∀ f : A, a f ∈ J.sections ⊤ ↔ f ∈ I)

def lift (K : Type*) [Field K] [Algebra K A]
    (h : ∀ f : A, a f ∈ J.sections ⊤ ↔ f ∈ I) :
    letI := scalars J a K
    I.restrictScalars K →ₗ[K] Γ(J.sheaf, ⊤) := by
  letI := scalars J a K
  refine
    { toFun := fun f => J.sectionMk (a f.val) ((h f.val).mpr f.property)
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    apply J.sheafι_app_injective
    change a (f.val+g.val) = a f.val + a g.val
    rw [map_add]
  · intro c f
    apply J.sheafι_app_injective
    change a (c • f.val) = a (algebraMap K A c) * a f.val
    rw [Algebra.smul_def,map_mul]

theorem lift_apply (f : I.restrictScalars K) :
    Scheme.Modules.Hom.app J.sheafι ⊤ (lift J a I K h f) = a f.val := rfl

theorem bijective (ha : Function.Bijective a) :
    Function.Bijective (lift J a I K h) := by
  constructor
  · intro f g e
    exact Subtype.ext (ha.1 (congrArg (Scheme.Modules.Hom.app J.sheafι ⊤) e))
  · intro s
    obtain ⟨f,hf⟩ := ha.2 (Scheme.Modules.Hom.app J.sheafι ⊤ s)
    have hs : a f ∈ J.sections ⊤ := hf.symm ▸ J.sheafι_app_mem ⊤ s
    exact ⟨⟨f,(h f).mp hs⟩,J.sheafι_app_injective _ hf⟩

def equivalence (K : Type*) [Field K] [Algebra K A]
    (h : ∀ f : A, a f ∈ J.sections ⊤ ↔ f ∈ I) (ha : Function.Bijective a) :
    letI := scalars J a K
    I.restrictScalars K ≃ₗ[K] Γ(J.sheaf, ⊤) := by
  letI := scalars J a K
  exact LinearEquiv.ofBijective _ (bijective (K := K) J a I h ha)

end
end EPI.SheafSection
