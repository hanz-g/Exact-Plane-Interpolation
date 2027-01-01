import EPIPaperIRulingRecognize

/-! Glue both labeled systems along arbitrary open overlaps. Only the base must be reduced. -/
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

variable [IsAlgClosed K] [AlgebraicGeometry.IsReduced X] [LocallyOfFiniteType φ]
    [IsSeparated J.blowupToBase]

theorem Certified.agree (u : Unambiguous t)
    {i : Y ⟶ X} {j : Z ⟶ X} [IsOpenImmersion i] [IsOpenImmersion j]
    {g : Fin n → (Y ⟶ J.blowup)} {h : Fin n → (Z ⟶ J.blowup)}
    (a : Certified I t (i ≫ b) (i ≫ φ) g) (d : Certified I t (j ≫ b) (j ≫ φ) h)
    (k : Fin n) : pullback.fst i j ≫ g k = pullback.snd i j ≫ h k := by
  have : AlgebraicGeometry.IsReduced Y := isReduced_of_isOpenImmersion i
  have := isReduced_of_isOpenImmersion (pullback.fst i j)
  have l := a.restrict (pullback.fst i j)
  rw [pullback.condition_assoc,pullback.condition_assoc] at l
  exact l.unique u (d.restrict (pullback.snd i j)) k

theorem Certified.glue (u : Unambiguous t) (V : X.OpenCover)
    (a : ∀ i, ∃ g, Certified I t (V.f i ≫ b) (V.f i ≫ φ) g) :
    ∃ f, Certified I t b φ f := by
  choose g l using a
  let f (k : Fin n) := V.glueMorphisms (fun i => g i k)
    (fun i j => Certified.agree (t:=t) u (l i) (l j) k)
  refine ⟨f,Certified.of_cover V ?_⟩
  intro i
  have e : (fun k => V.f i ≫ f k) = g i := funext fun k => V.ι_glueMorphisms _ _ _
  rw [e]
  exact l i

end
end EPI.Incidence.Coble.RulingPoint
