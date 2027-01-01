import EPIPaperIRulingGlue

/-! It suffices to find a certified neighborhood of each rational base point. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}} {J : U.IdealSheafData}
variable {I O L : J.blowup.IdealSheafData} {t : Tags K J n}
variable {b : X ⟶ U} {φ : X ⟶ SpecOf K} {f : Fin n → (X ⟶ J.blowup)}

variable [IsAlgClosed K] [LocallyOfFiniteType φ]

def Near (φ : X ⟶ SpecOf K) (Q : ∀ Y : Scheme.{u}, (Y ⟶ X) → Prop) :=
  ∀ x : SpecOf K ⟶ X, x ≫ φ = 𝟙 _ → ∃ (Y : Scheme.{u}) (i : Y ⟶ X),
    IsOpenImmersion i ∧ (∃ y : SpecOf K ⟶ Y, y ≫ i = x) ∧ Q Y i

theorem Near.cover {Q : ∀ Y : Scheme.{u}, (Y ⟶ X) → Prop} (h : Near φ Q) :
    ∃ V : X.OpenCover.{u}, ∀ i, Q (V.X i) (V.f i) := by
  have : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace φ
  have s (x : X) : ∃ (Y : Scheme.{u}) (i : Y ⟶ X), IsOpenImmersion i ∧
      x ∈ Set.range i ∧ Q Y i := by
    obtain ⟨z,w,d⟩ := nonempty_inter_closedPoints
      (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
    obtain ⟨Y,i,m,⟨y,t⟩,g⟩ := h (pointOfClosedPoint φ z d) (pointOfClosedPoint_comp φ z d)
    have u : z ∈ Set.range i := by
      refine ⟨y (IsLocalRing.closedPoint K),?_⟩
      change (y ≫ i) _ = z
      rw [t]
      exact pointOfClosedPoint_apply φ z d _
    exact ⟨Y,i,m,(specializes_iff_mem_closure.mpr w).mem_open i.opensRange.isOpen u,g⟩
  choose Y i m d g using s
  exact ⟨{ I₀ := X
           X := Y
           f := i
           mem₀ := by
             rw [Scheme.presieve₀_mem_precoverage_iff]
             exact ⟨fun x => ⟨x,d x⟩,m⟩ },g⟩

theorem Certified.global [AlgebraicGeometry.IsReduced X] [IsSeparated J.blowupToBase]
    (u : Unambiguous t) (l : Near φ (fun _ i => ∃ g, Certified I t (i ≫ b) (i ≫ φ) g)) :
    ∃ f, Certified I t b φ f := by
  obtain ⟨V,a⟩ := l.cover
  exact Certified.glue (t:=t) u V a

end
end EPI.Incidence.Coble.RulingPoint
