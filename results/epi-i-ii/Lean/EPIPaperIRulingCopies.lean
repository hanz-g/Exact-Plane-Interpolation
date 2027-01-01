import EPIPaperIRulingFiberIdeal

/-! Identify the exceptional part with a coproduct of copies of the base as a scheme over the original space. -/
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

open EPI.Incidence.Coble.ModifiedChart (exceptional residual)
variable [IsClosedImmersion b]

abbrev Repeat (X : Scheme.{u}) (n : ℕ) := ∐ (fun _ : Fin n => X)
abbrev inclusion (X : Scheme.{u}) {n : ℕ} (i : Fin n) :=
  Sigma.ι (fun _ : Fin n => X) i
abbrev bundle (g : Fin n → (X ⟶ Y)) : Repeat X n ⟶ Y :=
  Sigma.desc (f:=fun _ : Fin n => X) g

variable [IsSeparated J.blowupToBase]

theorem Sections.disjoint (c : Sections J I b f) {i j : Fin n} (h : i ≠ j) :
    Disjoint (Set.range (f i)) (Set.range (f j)) := by
  have := c.closed
  have s := disjoint_iff.mp (sup_eq_top_iff_disjoint_support.mp (c.separate h))
  refine Set.disjoint_left.mpr fun z u v => ?_
  have r (k) : Set.range (f k) ⊆ ((f k).ker.support : Set J.blowup) := by
    rw [Scheme.Hom.support_ker];exact subset_closure
  have a : z ∈ (f i).ker.support ⊓ (f j).ker.support := ⟨r _ u,r _ v⟩
  rw [s] at a
  exact a

theorem Sections.closed_bundle (c : Sections J I b f) : IsClosedImmersion (bundle f) := by
  have := c.closed
  exact isClosedImmersion_sigmaDesc (X:=fun _ : Fin n => X) f
    (fun _ _ h => c.disjoint h) (locallyFinite_of_finite _)

theorem Sections.ker_bundle (c : Sections J I b f) (e : b.ker = J) :
    (bundle f).ker = I ⊔ ModifiedChart.exceptional J := by
  have := c.closed_bundle
  rw [← (bundle f).iInf_ker_openCover_map_comp (sigmaOpenCover (fun _ : Fin n => X)),c.kernel e]
  apply iInf_congr
  intro i
  exact congrArg Scheme.Hom.ker (show inclusion X i ≫ bundle f = f i from Sigma.ι_comp_desc _ _)

def Sections.copies (c : Sections J I b f) (e : b.ker = J) :
    Repeat X n ≅ (I ⊔ ModifiedChart.exceptional J).subscheme := by
  have := c.closed_bundle
  have w := (I ⊔ ModifiedChart.exceptional J).ker_subschemeι.trans (c.ker_bundle e).symm
  have := IsClosedImmersion.isIso_lift _ _ w
  exact asIso (IsClosedImmersion.lift _ (bundle f) w.le)

theorem Sections.copies_fac (c : Sections J I b f) (e : b.ker = J) (j : Fin n) :
    inclusion X j ≫ (c.copies e).hom ≫ (I ⊔ ModifiedChart.exceptional J).subschemeι = f j := by
  rw [show (c.copies e).hom ≫ _ = bundle f from IsClosedImmersion.lift_fac _ _ _]
  exact Sigma.ι_comp_desc _ _

theorem Sections.copies_above (c : Sections J I b f) (e : b.ker = J) :
    (c.copies e).hom ≫ (I ⊔ ModifiedChart.exceptional J).subschemeι ≫ J.blowupToBase =
      bundle (fun _ : Fin n => b) := by
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc (c.copies e).hom,← Category.assoc,c.copies_fac,c.above,bundle,Sigma.ι_comp_desc]

end
end EPI.Incidence.Coble.RulingPoint
