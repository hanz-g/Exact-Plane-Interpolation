import BiranIISecondRelativeTagArrows

/-! The diagram of the second Rees charts over the actual tag cover.
Mixed-arrow compatibility follows from the Cartesian property of the
supplied original off-support arrows, not from another gluing hypothesis. -/
namespace BiranII.SecondRelativeReesFixedDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstCenterRelativeIndex BiranII.SecondRelativeTagCover BiranII.SecondRelativeTagArrows
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {X : Scheme.{u}} {ν : Type w} (U : ν → X.Opens) (W : X.Opens)

structure ReesChartData where
  piece (a : ν) : Scheme.{u}
  projection (a : ν) : piece a ⟶ (U a).toScheme
  offLift (a : ν) (O : X.Opens) (_hOff : O ≤ W) (_hOwn : O ≤ U a) :
    O.toScheme ⟶ piece a
  offPullback (a : ν) (O : X.Opens) (hOff : O ≤ W) (hOwn : O ≤ U a) :
    IsPullback (offLift a O hOff hOwn) (𝟙 O.toScheme) (projection a) (X.homOfLE hOwn)

variable {U W} (D : ReesChartData U W)

theorem ReesChartData.offLift_unique (a : ν) (O : X.Opens) (hOff : O ≤ W) (hOwn : O ≤ U a)
    (x : O.toScheme ⟶ D.piece a) (hx : x ≫ D.projection a = X.homOfLE hOwn) :
    x = D.offLift a O hOff hOwn := by
  let HP := D.offPullback a O hOff hOwn
  have h : x ≫ D.projection a = 𝟙 O.toScheme ≫ X.homOfLE hOwn :=
    hx.trans (Category.id_comp _).symm
  let d : O.toScheme ⟶ O.toScheme := HP.lift x (𝟙 O.toScheme) h
  have hd : d = 𝟙 O.toScheme :=
    (Category.comp_id d).symm.trans (HP.lift_snd x (𝟙 O.toScheme) h)
  calc
    x = d ≫ D.offLift a O hOff hOwn := (HP.lift_fst x (𝟙 O.toScheme) h).symm
    _ = D.offLift a O hOff hOwn := by rw [hd, Category.id_comp]

theorem ReesChartData.offLift_comp (a : ν) {O T : X.Opens}
    (hOT : O ≤ T) (hT : T ≤ W) (hU : T ≤ U a) :
    X.homOfLE hOT ≫ D.offLift a T hT hU =
      D.offLift a O (hOT.trans hT) (hOT.trans hU) := by
  apply D.offLift_unique
  have he : D.offLift a T hT hU ≫ D.projection a = X.homOfLE hU :=
    (D.offPullback a T hT hU).w.trans (Category.id_comp _)
  rw [Category.assoc, he, X.homOfLE_homOfLE]

def fixedReesPiece (a : FirstCenterTag U W) : Scheme.{u} :=
  match a.tag with
  | Sum.inl i => D.piece i
  | Sum.inr O => O.val.toScheme

def fixedReesProjection (a : FirstCenterTag U W) : fixedReesPiece D a ⟶ a.baseOpen.toScheme :=
  match a with
  | ⟨Sum.inl i⟩ => D.projection i
  | ⟨Sum.inr O⟩ => 𝟙 O.val.toScheme

def fixedReesTransition {a b : FirstCenterTag U W} (f : a ⟶ b) :
    fixedReesPiece D a ⟶ fixedReesPiece D b := by
  rcases a with ⟨a | O⟩ <;> rcases b with ⟨b | T⟩
  · have hab : a = b := f.le
    exact eqToHom (congrArg D.piece hab)
  · exact (show False from f.le).elim
  · exact D.offLift b O.val O.property (show O.val ≤ U b from f.le)
  · exact X.homOfLE (show O.val ≤ T.val from f.le)

private theorem fixedReesTransition_id (a : FirstCenterTag U W) :
    fixedReesTransition D (𝟙 a) = 𝟙 (fixedReesPiece D a) := by
  rcases a with ⟨a | O⟩
  · rfl
  · exact X.homOfLE_rfl O.val

private theorem fixedReesTransition_comp {a b c : FirstCenterTag U W} (f : a ⟶ b) (g : b ⟶ c) :
    fixedReesTransition D (f ≫ g) = fixedReesTransition D f ≫ fixedReesTransition D g := by
  rcases a with ⟨a | O⟩ <;> rcases b with ⟨b | T⟩ <;> rcases c with ⟨c | V⟩
  · have hab : a = b := f.le
    subst b
    have hac : a = c := g.le
    subst c
    have hf : f = 𝟙 _ := Subsingleton.elim _ _
    have hg : g = 𝟙 _ := Subsingleton.elim _ _
    rw [hf, hg]
    simp only [Category.id_comp, fixedReesTransition_id]
  · exact (show False from g.le).elim
  · exact (show False from f.le).elim
  · exact (show False from f.le).elim
  · have hb : b = c := g.le
    subst c
    have hg : g = 𝟙 _ := Subsingleton.elim _ _
    rw [hg]
    simp only [Category.comp_id, fixedReesTransition_id]
  · exact (show False from g.le).elim
  · exact (D.offLift_comp c (show O.val ≤ T.val from f.le) T.property
      (show T.val ≤ U c from g.le)).symm
  · exact (X.homOfLE_homOfLE (show O.val ≤ T.val from f.le)
      (show T.val ≤ V.val from g.le)).symm

def physicalFixedReesDiagram : FirstCenterTag U W ⥤ Scheme.{u} where
  obj := fixedReesPiece D
  map := fixedReesTransition D
  map_id := fixedReesTransition_id D
  map_comp := fixedReesTransition_comp D

end
end BiranII.SecondRelativeReesFixedDiagram
