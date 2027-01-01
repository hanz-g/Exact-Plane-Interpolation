import EPIPaperIActualInitialWeightTwistedFiniteAmbientWeightLift

/-! Actual initial-weight-zero inclusion identifies the literal
original line T. The same iso carries every canonical weighted
inclusion to its actual structure-sheaf inclusion and right unitor. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace RingTheory.Sequence
open MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X G : Scheme.{u}}

theorem actual_native_initial_weight_zero_line_iso {ι : Type v}
    (j : G ⟶ X)
    (I : ℕ → X.IdealSheafData) (t : Γ(X,⊤))
    (ν : ℕ) (hν : 0 < ν) (U : ι → X.affineOpens)
    (hcover : ⨆ i, (U i).val = ⊤) (x : ∀ i, Γ(X,(U i).val))
    (hI : ∀ i w, (I w).ideal (U i) =
      initialWeightIdeal (x i) (X.presheaf.map (U i).val.leTop.op t) ν w)
    (hJ : ∀ i, j.ker.ideal (U i) =
      Ideal.span ({x i,X.presheaf.map (U i).val.leTop.op t} : Set Γ(X,(U i).val)))
    (T : X.Modules) :
    let H : Antitone I := antitone_nat_of_succ_le
      (fun k => actual_native_initial_weight_successor I t ν k U hcover x hI)
    ∃ E : T ⊗ (I 0).sheaf ≅ T,
      ∀ w : ℕ, (T ◁ (I w).sheafHomOfLE (H (Nat.zero_le w))) ≫ E.hom =
        (T ◁ (I w).sheafι) ≫ (ρ_ T).hom := by
  let H : Antitone I := antitone_nat_of_succ_le
    (fun k => actual_native_initial_weight_successor I t ν k U hcover x hI)
  have hI₀ : I 0 = (⊤ : X.IdealSheafData) := by
    have h := (actual_native_initial_weight_global_veronese j I t ν 0 hν U hcover x hI hJ).2.1
    simpa only [Nat.mul_zero,pow_zero,Scheme.IdealSheafData.one_eq_top] using h
  let O : X.Modules := 𝟙_ X.Modules
  let F : X.Modules ⥤ X.Modules := tensorLeft T
  let i₀ : (I 0).sheaf ⟶ O := (I 0).sheafι
  let hi₀ : IsIso (I 0).sheafι := by
    rw [hI₀]
    infer_instance
  let eI : (I 0).sheaf ≅ O := @asIso X.Modules _ _ _ i₀ hi₀
  let E : T ⊗ (I 0).sheaf ≅ T := F.mapIso eI ≪≫ ρ_ T
  refine ⟨E,?_⟩
  intro w
  let i : (I w).sheaf ⟶ O := (I w).sheafι
  let a : (I w).sheaf ⟶ (I 0).sheaf := (I w).sheafHomOfLE (H (Nat.zero_le w))
  have ha : a ≫ i₀ = i := (I w).sheafHomOfLE_sheafι (H (Nat.zero_le w))
  have hc : F.map a ≫ F.map i₀ = F.map i :=
    (CategoryTheory.Functor.map_comp F a i₀).symm.trans
      (congrArg (fun b : (I w).sheaf ⟶ O => F.map b) ha)
  change F.map a ≫ (F.map i₀ ≫ (ρ_ T).hom) = F.map i ≫ (ρ_ T).hom
  exact (Category.assoc (F.map a) (F.map i₀) (ρ_ T).hom).symm.trans
    (congrArg (fun b : F.obj (I w).sheaf ⟶ F.obj O => b ≫ (ρ_ T).hom) hc)

end
end EPIPaperI.ActualInitialWeightIdeals
