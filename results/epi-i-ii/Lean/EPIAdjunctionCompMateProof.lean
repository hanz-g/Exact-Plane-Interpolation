import Mathlib.CategoryTheory.Adjunction.Basic

/-! Compose already supplied mate and transpose proofs before specializing sheaves. -/

open CategoryTheory

namespace EPI.AdjunctionProofSteps

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} {E : Type u₂} {Z : Type u₃}
variable [Category.{v₁} C] [Category.{v₂} E] [Category.{v₃} Z]
variable {F : C ⥤ E} {U : E ⥤ C} {G : E ⥤ Z} {V : Z ⥤ E}

/-- The composite transpose of a mapped arrow followed by an arrow with known transpose. -/
theorem comp_homEquiv_map_of_transpose (A : F ⊣ U) (B : G ⊣ V)
    (X : C) (Q : E) (Y : Z) (g : F.obj X ⟶ Q) (a : G.obj Q ⟶ Y)
    (b : Q ⟶ V.obj Y) (hb : B.homEquiv Q Y a = b) :
    (A.comp B).homEquiv X Y (G.map g ≫ a) = A.homEquiv X (V.obj Y) (g ≫ b) := by
  have hh : B.homEquiv (F.obj X) Y (G.map g ≫ a) = g ≫ b :=
    (B.homEquiv_naturality_left g a).trans (congrArg (fun x : Q ⟶ V.obj Y => g ≫ x) hb)
  rw [Adjunction.comp_homEquiv]
  exact congrArg (A.homEquiv X (V.obj Y)) hh

/-- Paste the composite transpose with a proven mate equation and a proven factorization. -/
theorem transpose_of_comp_mate {L : C ⥤ Z} {R : Z ⥤ C}
    (A : F ⊣ U) (B : G ⊣ V) (P : L ⊣ R)
    (X : C) (Q : E) (Y : Z) (e : L.obj X ⟶ G.obj (F.obj X)) (c : L.obj X ⟶ Y)
    (g : F.obj X ⟶ Q) (a : G.obj Q ⟶ Y) (b : Q ⟶ V.obj Y)
    (r : U.obj (V.obj Y) ⟶ R.obj Y)
    (hc : c = e ≫ (G.map g ≫ a))
    (hm : P.homEquiv X Y (e ≫ (G.map g ≫ a)) =
      (A.comp B).homEquiv X Y (G.map g ≫ a) ≫ r)
    (hb : B.homEquiv Q Y a = b) :
    P.homEquiv X Y c = A.homEquiv X (V.obj Y) (g ≫ b) ≫ r := by
  exact (congrArg (P.homEquiv X Y) hc).trans
    (hm.trans (congrArg (fun x : X ⟶ U.obj (V.obj Y) => x ≫ r)
      (comp_homEquiv_map_of_transpose A B X Q Y g a b hb)))

end EPI.AdjunctionProofSteps
