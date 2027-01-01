import EPIPaperIBridgeComparisonNonzeroComparison

/-! One nonzero contact and the degree-zero class suffice to obtain a global isomorphism -/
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

theorem nonzero_on_full [isInvertible Y D]
    (h : μ (pb t) _ _ ≫ (pb t).map a =
      evaluate (across c j n).hom ((pb t).map z ≫ (pullbackObjUnitIso t).hom))
    (hz : atNode c z ≠ 0) : bundled a ≠ 0 := by
  have hv : (pb t).map z ≫ (pullbackObjUnitIso t).hom ≠ 0 :=
    fun e => hz (by rw [atNode,e,comp_zero])
  have ha : a ≠ 0 := by
    intro e
    apply evaluation_ne_zero (across c j n) hv
    rw [← h,e,Functor.map_zero,comp_zero]
  exact fun v => ha ((cancel_epi (Functor.Monoidal.μIso (pb s) A E).inv).mp
    (v.trans comp_zero.symm))

theorem comparison_iso [isInvertible Y D] [isInvertible Y A] [isInvertible Y E]
    (field : IsField Γ(Z,⊤)) (u : Nonempty ((pb s).obj (A ⊗ E) ≅ (pb s).obj D))
    (h : μ (pb t) _ _ ≫ (pb t).map a =
      evaluate (across c j n).hom ((pb t).map z ≫ (pullbackObjUnitIso t).hom))
    (hz : atNode c z ≠ 0) :
    ∃ v : (pb s).obj (A ⊗ E) ≅ (pb s).obj D, v.hom = bundled a := by
  obtain ⟨v⟩ := u
  have := iso_of_nonzero field v (nonzero_on_full c j n z a h hz)
  exact ⟨asIso (bundled a),rfl⟩

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
