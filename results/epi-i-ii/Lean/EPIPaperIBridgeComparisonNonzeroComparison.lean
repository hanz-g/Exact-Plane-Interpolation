import EPIPaperIScalarBothContactTraces
import EPIEllipticExtensionDistinctLines

/-! An invertible tensor factor detects a nonzero trace -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X Y Z S C B : Scheme.{u}} {p : Y ⟶ X} {s : Z ⟶ Y} {b : Z ⟶ X}
    {v : B ⟶ X} {w : B ⟶ Y} {t : B ⟶ Z} {M N : X.Modules}
local notation "pb" => Scheme.Modules.pullback
open MonoidalCategory Functor.LaxMonoidal
variable {A D E : Y.Modules} {l : S ⟶ Y} {d : B ⟶ S}
    (c : w = t ≫ s) (j : w = d ≫ l)
    (n : (pb l).obj A ≅ (pb l).obj D)
    (z : (pb s).obj E ⟶ 𝟙_ Z.Modules)
    (a : (pb s).obj A ⊗ (pb s).obj E ⟶ (pb s).obj D)
open CategoryTheory.Limits BraidedCategory
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

theorem evaluation_ne_zero (v : A ≅ D) [isInvertible Y D]
    {z : E ⟶ 𝟙_ Y.Modules} (h : z ≠ 0) : evaluate v.hom z ≠ 0 := by
  intro e
  rw [evaluate,tensorHom_def,Category.assoc] at e
  have q : D ◁ z ≫ (ρ_ D).hom = 0 :=
    (cancel_epi (v.hom ▷ E)).mp (e.trans comp_zero.symm)
  have r : D ◁ z = 0 := (cancel_mono (ρ_ D).hom).mp (q.trans zero_comp.symm)
  apply h
  let L : InvertibleSheaf Y := ⟨D,inferInstance⟩
  apply L.tensorRightDualEquivalence.inverse.map_injective
  rw [Functor.map_zero]
  change z ▷ D = 0
  apply (cancel_epi (β_ D E).hom).mp
  rw [← braiding_naturality_right,r,zero_comp,comp_zero]

theorem iso_of_nonzero [isInvertible Y A] (field : IsField Γ(Y,⊤))
    (v : A ≅ D) {u : A ⟶ D} (h : u ≠ 0) : IsIso u := by
  have k : u ≫ v.inv ≠ 0 :=
    fun e => h ((cancel_mono v.inv).mp (e.trans zero_comp.symm))
  have := Hom.isIso_of_ne_zero_of_isField_of_isInvertible (u ≫ v.inv) field k
  have e : (u ≫ v.inv) ≫ v.hom = u := by simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact e ▸ (inferInstance : IsIso ((u ≫ v.inv) ≫ v.hom))

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
