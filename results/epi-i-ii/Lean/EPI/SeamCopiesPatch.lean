import EPI.SeamCopiesRange

/-! A local split equation and its labelled sections over a base open. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {X Y Z : Scheme.{u}} {n : ℕ}
structure Patch (n : ℕ) (Z : Scheme.{u}) where
  A : Type u
  [ringA : CommRing A]
  B : Type u
  [ringB : CommRing B]
  [alg : Algebra A B]
  splitAlg : B ≃ₐ[A] (Fin n → A)
  toBase : SpecOf A ⟶ Z
  [op : IsOpenImmersion toBase]

attribute [instance] Patch.ringA Patch.ringB Patch.alg Patch.op

variable (p : Patch n Z)

def projectionOf : SpecOf p.B ⟶ SpecOf p.A := projection p.A p.B

def arrow : SpecOf p.B ⟶ total n Z := display p.splitAlg p.toBase

instance arrow_open : IsOpenImmersion (arrow p) := display_open p.splitAlg p.toBase

theorem above : IsPullback (projectionOf p) (arrow p) p.toBase (forget n Z) :=
  full_preimage p.splitAlg p.toBase

theorem above_range (z : total n Z) :
    z ∈ Set.range (arrow p) ↔ forget n Z z ∈ Set.range p.toBase :=
  display_range p.splitAlg p.toBase z

def evaluation (i : Fin n) : SpecOf p.A ⟶ SpecOf p.B :=
  Spec.map (CommRingCat.ofHom (read p.splitAlg i))

theorem evaluated (i : Fin n) :
    evaluation p i ≫ arrow p = p.toBase ≫ sectionOf Z i :=
  display_read p.splitAlg p.toBase i

theorem evaluation_base (i : Fin n) : evaluation p i ≫ projectionOf p = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (read p.splitAlg i)) ≫ projection p.A p.B = _
  rw [← split_restrict,Category.assoc,split_base,on_copy]

end
end EPI.Incidence.Coble.Copies
