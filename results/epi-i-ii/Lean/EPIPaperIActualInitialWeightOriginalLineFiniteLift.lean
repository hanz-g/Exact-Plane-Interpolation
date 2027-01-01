import EPIPaperIActualInitialWeightZeroLineIso
import EPIPaperINativeAmbientStalkGlobalLiftTargetIso

/-! Original Lemma 3.1 starts with a section of the marked line T,
not of an arbitrarily identified module. The proven Veronese identity
gives I_0 = the unit ideal. Its actual inclusion and the native right
unitor identify weight zero with the same marked line. Finite
ambient-stalk membership therefore gives a unique global section in
the true weighted ideal, with the original inclusion into T. -/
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

theorem actual_native_weighted_original_line_germ_iff_global_weight {ι : Type v}
    (j : G ⟶ X) [IsClosedImmersion j] [IsIntegral G]
    (I : ℕ → X.IdealSheafData) (t : Γ(X,⊤))
    (ν : ℕ) (hν : 0 < ν) (U : ι → X.affineOpens)
    (hcover : ⨆ i, (U i).val = ⊤) (x : ∀ i, Γ(X,(U i).val))
    (hI : ∀ i w, (I w).ideal (U i) =
      initialWeightIdeal (x i) (X.presheaf.map (U i).val.leTop.op t) ν w)
    (hJ : ∀ i, j.ker.ideal (U i) =
      Ideal.span ({x i,X.presheaf.map (U i).val.leTop.op t} : Set Γ(X,(U i).val)))
    (hreg : ∀ i, IsWeaklyRegular Γ(X,(U i).val)
      [x i,X.presheaf.map (U i).val.leTop.op t])
    (T : X.Modules) (hT : HasNativeCofinalFrames T)
    (w : ℕ) :
    let M : X.Modules := T ⊗ (I w).sheaf
    let p : M ⟶ T := (T ◁ (I w).sheafι) ≫ (ρ_ T).hom
    let η := j (genericPoint G)
    ∀ z : Γ(T,⊤),
      (∃ y : M.presheaf.stalk η,
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat η).map p.mapPresheaf y =
          T.presheaf.germ ⊤ η (Opens.mem_top η) z) ↔
      ∃! y : Γ(M,⊤), Scheme.Modules.Hom.app p ⊤ y = z := by
  let H : Antitone I := antitone_nat_of_succ_le
    (fun k => actual_native_initial_weight_successor I t ν k U hcover x hI)
  let A₀ : X.Modules := T ⊗ (I 0).sheaf
  let M : X.Modules := T ⊗ (I w).sheaf
  let f : M ⟶ A₀ := T ◁ (I w).sheafHomOfLE (H (Nat.zero_le w))
  let p : M ⟶ T := (T ◁ (I w).sheafι) ≫ (ρ_ T).hom
  let η : X := j (genericPoint G)
  obtain ⟨E,hE⟩ := actual_native_initial_weight_zero_line_iso
    j I t ν hν U hcover x hI hJ T
  have hcomp : f ≫ E.hom = p := hE w
  have hfin := actual_native_weighted_twisted_ambient_germ_iff_finite_weight_lift
    j I t ν hν U hcover x hI hJ hreg T hT 0 w (Nat.zero_le w)
  change ∀ z : Γ(T,⊤),
    (∃ y : M.presheaf.stalk η,
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat η).map p.mapPresheaf y =
        T.presheaf.germ ⊤ η (Opens.mem_top η) z) ↔
    ∃! y : Γ(M,⊤), Scheme.Modules.Hom.app p ⊤ y = z
  intro z
  let z₀ : Γ(A₀,⊤) := Scheme.Modules.Hom.app E.inv ⊤ z
  have htr := actual_native_ambient_stalk_global_lift_target_iso f E p hcomp η z
  exact htr.1.trans ((hfin z₀).trans htr.2.symm)

end
end EPIPaperI.ActualInitialWeightIdeals
