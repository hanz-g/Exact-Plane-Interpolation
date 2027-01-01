import EPIPaperIActualInitialWeightOriginalLineFiniteLift

/-! The last sentence of the weight induction in original Lemma 3.1.
The actual maximal weight at the ambient generic stalk has its unique
global weighted lift, and the same canonical initial symbol is nonzero
at the generic point, hence nonzero globally. The all-open numerator
formula uses the identical actual quotient isomorphism. The existence
of a maximal weight in the geometric arc is a separate issue. -/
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
variable {X G : Scheme.{u}}

theorem actual_native_weighted_maximal_germ_symbol_nonzero {ι : Type v}
    (j : G ⟶ X) [IsClosedImmersion j] [IsIntegral G]
    (I : ℕ → X.IdealSheafData) (t : Γ(X,⊤))
    (ν m r : ℕ) (hr : r < ν) (U : ι → X.affineOpens)
    (hcover : ⨆ i, (U i).val = ⊤) (x : ∀ i, Γ(X,(U i).val))
    (hI : ∀ i w, (I w).ideal (U i) =
      initialWeightIdeal (x i) (X.presheaf.map (U i).val.leTop.op t) ν w)
    (hJ : ∀ i, j.ker.ideal (U i) =
      Ideal.span ({x i,X.presheaf.map (U i).val.leTop.op t} : Set Γ(X,(U i).val)))
    (hreg : ∀ i, IsWeaklyRegular Γ(X,(U i).val)
      [x i,X.presheaf.map (U i).val.leTop.op t])
    (T : X.Modules) (hT : HasNativeCofinalFrames T) :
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
    let pB : T ⊗ B ⟶ T := (T ◁ (I (ν*m+r+1)).sheafι) ≫ (ρ_ T).hom
    let η := j (genericPoint G)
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
      ∀ z : Γ(T,⊤),
        (∃ y : (T ⊗ A).presheaf.stalk η,
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat η).map pA.mapPresheaf y =
            T.presheaf.germ ⊤ η (Opens.mem_top η) z) →
        (¬ ∃ y : (T ⊗ B).presheaf.stalk η,
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat η).map pB.mapPresheaf y =
            T.presheaf.germ ⊤ η (Opens.mem_top η) z) →
        ∃! y : Γ(T ⊗ A,⊤), Scheme.Modules.Hom.app pA ⊤ y = z ∧
          (show Γ(N,⊤) from Scheme.Modules.Hom.app (e₀ ≪≫ E).hom ⊤
            (Scheme.Modules.Hom.app (T ◁ cokernel.π f) ⊤ y)) ≠ 0 ∧
          g.pullbackSectionsLE N ⊤ ⊤ g.preimage_top.ge
            (show Γ(N,⊤) from Scheme.Modules.Hom.app (e₀ ≪≫ E).hom ⊤
              (Scheme.Modules.Hom.app (T ◁ cokernel.π f) ⊤ y)) ≠ 0 := by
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
  let pB : T ⊗ B ⟶ T := (T ◁ (I (ν*m+r+1)).sheafι) ≫ (ρ_ T).hom
  let η : X := j (genericPoint G)
  obtain ⟨E,hE,hS⟩ := actual_native_weighted_twisted_generic_zero_iff_successor_lift
    j I t ν m r hr U hcover x hI hJ hreg T hT
  refine ⟨E,hE,?_⟩
  have hcomp : (T ◁ f) ≫ pA = pB := by
    let O : X.Modules := 𝟙_ X.Modules
    let F : X.Modules ⥤ X.Modules := tensorLeft T
    let iA : A ⟶ O := (I (ν*m+r)).sheafι
    let iB : B ⟶ O := (I (ν*m+r+1)).sheafι
    have ha : f ≫ iA = iB := (I (ν*m+r+1)).sheafHomOfLE_sheafι hB
    have hc : F.map f ≫ F.map iA = F.map iB :=
      (CategoryTheory.Functor.map_comp F f iA).symm.trans
        (congrArg (fun a : B ⟶ O => F.map a) ha)
    change F.map f ≫ (F.map iA ≫ (ρ_ T).hom) = F.map iB ≫ (ρ_ T).hom
    exact (Category.assoc (F.map f) (F.map iA) (ρ_ T).hom).symm.trans
      (congrArg (fun a : F.obj B ⟶ F.obj O => a ≫ (ρ_ T).hom) hc)
  have hν : 0 < ν := (Nat.zero_le r).trans_lt hr
  have hLift := actual_native_weighted_original_line_germ_iff_global_weight
    j I t ν hν U hcover x hI hJ hreg T hT (ν*m+r)
  intro z hz hn
  obtain ⟨y,hy,huniq⟩ := (hLift z).mp hz
  let σ : Γ(T ⊗ A,⊤) → Γ(N,⊤) := fun a =>
    Scheme.Modules.Hom.app (e₀ ≪≫ E).hom ⊤ (Scheme.Modules.Hom.app (T ◁ cokernel.π f) ⊤ a)
  let ρ := g.pullbackSectionsLE N ⊤ ⊤ g.preimage_top.ge
  have hng : ρ (σ y) ≠ 0 := by
    intro hzero
    obtain ⟨yb,hyb,_⟩ := (hS y).mp hzero
    have hp : Scheme.Modules.Hom.app pB ⊤ yb =
        Scheme.Modules.Hom.app pA ⊤ (Scheme.Modules.Hom.app (T ◁ f) ⊤ yb) :=
      congrArg (fun a : T ⊗ B ⟶ T => Scheme.Modules.Hom.app a ⊤ yb) hcomp.symm
    have hpby : Scheme.Modules.Hom.app pB ⊤ yb = z :=
      hp.trans ((congrArg (Scheme.Modules.Hom.app pA ⊤) hyb).trans hy)
    apply hn
    refine ⟨(T ⊗ B).presheaf.germ ⊤ η (Opens.mem_top η) yb,?_⟩
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ η (Opens.mem_top η) pB.mapPresheaf yb).trans
      (congrArg (T.presheaf.germ ⊤ η (Opens.mem_top η)) hpby)
  have hsg : σ y ≠ 0 := by
    intro hzero
    exact hng ((congrArg ρ hzero).trans (map_zero ρ))
  exact ⟨y,⟨hy,hsg,hng⟩,fun y' hy' => huniq y' hy'.1⟩

end
end EPIPaperI.ActualInitialWeightIdeals
