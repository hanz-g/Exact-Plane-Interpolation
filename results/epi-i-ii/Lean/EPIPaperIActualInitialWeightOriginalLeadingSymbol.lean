import EPIPaperIActualInitialWeightOriginalGreatestGermWeight

/-! The complete single-curve weight-induction output for original
Lemma 3.1 on the supplied actual integral locally Noetherian scheme:
choose its own greatest ambient weight for the actual nonzero z, lift
that exact z globally, and get the same actual nonzero leading symbol
with literal numerator readback. The geometric second-arc chart and
extension cocycle still must be supplied separately. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits RingTheory.Sequence Opposite TopologicalSpace
open MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.ActualInitialWeightRees EPI.ActualOpenDualFrame
open EPI.ActualSiteTensorSection EPI.ActualNativePullbackSections
open BiranII.NativeGenericPointModule BiranII.NativeTwoOpenSectionLift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X G : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem actual_native_weighted_original_line_leading_symbol {ι : Type v}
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
    (z : Γ(T,⊤)) (hz : z ≠ 0) :
    let η := j (genericPoint G)
    let D : ℕ → X.Modules := fun w => T ⊗ (I w).sheaf
    let p (w : ℕ) : D w ⟶ T := (T ◁ (I w).sheafι) ≫ (ρ_ T).hom
    let P (w : ℕ) : Prop := ∃ y : (D w).presheaf.stalk η,
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat η).map (p w).mapPresheaf y =
        T.presheaf.germ ⊤ η (Opens.mem_top η) z
    ∃ m r : ℕ, r < ν ∧ P (ν*m+r) ∧ (∀ n, ν*m+r < n → ¬ P n) ∧
      (
          let hB := actual_native_initial_weight_successor I t ν (ν*m+r) U hcover x hI
          let A : X.Modules := (I (ν*m+r)).sheaf
          let B : X.Modules := (I (ν*m+r+1)).sheaf
          let f : B ⟶ A := (I (ν*m+r+1)).sheafHomOfLE hB
          let C : X.Modules := cokernel f
          let S : G.Modules := nativePulledReesSymPower j (I ν) m
          let L : G.Modules := (Scheme.Modules.pullback j).obj T
          let N : G.Modules := siteTensor L S
          let g := nativeGenericPointArrow G
          let e₀ : T ⊗ C ≅ siteTensor T C :=
            (SheafOfModules.tensorUnderlyingIso (R := X.sheaf) T C) ≪≫
              (TauCeti.SheafOfModules.tensorProductIso X.sheaf T C).symm
          let pA : T ⊗ A ⟶ T := (T ◁ (I (ν*m+r)).sheafι) ≫ (ρ_ T).hom
          ∃ E : siteTensor T C ≅ (Scheme.Modules.pushforward j).obj N,
            (∀ (V : X.Opens) (a : Γ(T,V))
              (s : Fin m → Γ((I ν).reesAlgebra.obj.X 1,V))
              (b : Γ(A,V)),
              ((I (ν*m+r)).sheafι.app V b : Γ(X,V)) =
                HMul.hMul (α := Γ(X,V)) (β := Γ(X,V)) (γ := Γ(X,V))
                  ((X.presheaf.map V.leTop.op t)^r)
                  (((I ν)^m).sheafι.app V (nativeWeightedReesNumerator (I ν) V m s)) →
              Scheme.Modules.Hom.app E.hom V
                (pureSection T C V a ((cokernel.π f).app V b)) =
              pureSection L S (j ⁻¹ᵁ V) (actualNativePullSection j T V a)
                (nativeWeightedSymWord j (I ν) V m s)) ∧
            ∃! y : Γ(T ⊗ A,⊤), Scheme.Modules.Hom.app pA ⊤ y = z ∧
              (show Γ(N,⊤) from Scheme.Modules.Hom.app (e₀ ≪≫ E).hom ⊤
                (Scheme.Modules.Hom.app (T ◁ cokernel.π f) ⊤ y)) ≠ 0 ∧
              g.pullbackSectionsLE N ⊤ ⊤ g.preimage_top.ge
                (show Γ(N,⊤) from Scheme.Modules.Hom.app (e₀ ≪≫ E).hom ⊤
                  (Scheme.Modules.Hom.app (T ◁ cokernel.π f) ⊤ y)) ≠ 0) := by
  let η : X := j (genericPoint G)
  let D : ℕ → X.Modules := fun w => T ⊗ (I w).sheaf
  let p (w : ℕ) : D w ⟶ T := (T ◁ (I w).sheafι) ≫ (ρ_ T).hom
  let P (w : ℕ) : Prop := ∃ y : (D w).presheaf.stalk η,
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat η).map (p w).mapPresheaf y =
      T.presheaf.germ ⊤ η (Opens.mem_top η) z
  obtain ⟨w,hw,hgt⟩ := actual_native_weighted_original_line_has_greatest_germ_weight
    j I t ν hν U hcover x hI hJ hreg T hT z hz
  let m := w/ν
  let r := w%ν
  have heq : ν*m+r = w := Nat.div_add_mod w ν
  have hr : r < ν := Nat.mod_lt w hν
  have hP : P (ν*m+r) := Eq.mp (congrArg P heq.symm) hw
  have hMax (n : ℕ) (hn : ν*m+r < n) : ¬ P n :=
    hgt n (Eq.mp (congrArg (fun c : ℕ => c < n) heq) hn)
  have hNo : ¬ P (ν*m+r+1) := hMax _ (Nat.lt_succ_self _)
  obtain ⟨E,hE,hS⟩ := actual_native_weighted_maximal_germ_symbol_nonzero
    j I t ν m r hr U hcover x hI hJ hreg T hT
  exact ⟨m,r,hr,hP,hMax,E,hE,hS z hP hNo⟩

end
end EPIPaperI.ActualInitialWeightIdeals
