import EPIPaperIActualInitialWeightTwistedGenericSuccessorLift
import Mathlib.Topology.Sheaves.Stalks

/-! Actual ambient-stalk form of original Lemma 3.1: membership at
the generic point of the specified closed curve in the true next
weighted ideal yields global membership in that ideal. The local
lift is recovered from the actual stalk and then the original
twisted symbol's generic vanishing criterion is used. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace RingTheory.Sequence
open MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.ActualInitialWeightRees EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeGenericPointModule
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X G : Scheme.{u}}

theorem actual_native_weighted_twisted_ambient_germ_iff_successor_lift {ι : Type v}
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
    let A : X.Modules := T ⊗ (I (ν*m+r)).sheaf
    let B : X.Modules := T ⊗ (I (ν*m+r+1)).sheaf
    let f : B ⟶ A := T ◁ (I (ν*m+r+1)).sheafHomOfLE hB
    let η := j (genericPoint G)
    ∀ z : Γ(A,⊤),
      (∃ y : B.presheaf.stalk η,
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat η).map f.mapPresheaf y =
          A.presheaf.germ ⊤ η (Opens.mem_top η) z) ↔
      ∃! y : Γ(B,⊤), Scheme.Modules.Hom.app f ⊤ y = z := by
  let hB := actual_native_initial_weight_successor I t ν (ν*m+r) U hcover x hI
  let A₀ : X.Modules := (I (ν*m+r)).sheaf
  let B₀ : X.Modules := (I (ν*m+r+1)).sheaf
  let f₀ : B₀ ⟶ A₀ := (I (ν*m+r+1)).sheafHomOfLE hB
  let C : X.Modules := cokernel f₀
  let A : X.Modules := T ⊗ A₀
  let B : X.Modules := T ⊗ B₀
  let f : B ⟶ A := T ◁ f₀
  let η := j (genericPoint G)
  let σ : B.presheaf.stalk η → A.presheaf.stalk η :=
    fun u => (TopCat.Presheaf.stalkFunctor AddCommGrpCat η).map f.mapPresheaf u
  change ∀ z : Γ(A,⊤),
    (∃ y : B.presheaf.stalk η, σ y = A.presheaf.germ ⊤ η (Opens.mem_top η) z) ↔
      ∃! y : Γ(B,⊤), Scheme.Modules.Hom.app f ⊤ y = z
  intro z
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨W,hW,y,hy⟩ := TopCat.Presheaf.exists_germ_eq B.presheaf (x := η) u
    have hgerm : A.presheaf.germ W η hW (Scheme.Modules.Hom.app f W y) =
        A.presheaf.germ ⊤ η (Opens.mem_top η) z :=
      (TopCat.Presheaf.stalkFunctor_map_germ_apply W η hW f.mapPresheaf y).symm.trans
        ((congrArg σ hy).trans hu)
    obtain ⟨V,hV,iW,iTop,heq⟩ := A.presheaf.germ_eq η hW (Opens.mem_top η)
      (Scheme.Modules.Hom.app f W y) z hgerm
    let v := B.presheaf.map iW.op y
    have hnv : Scheme.Modules.Hom.app f V v =
        A.presheaf.map iW.op (Scheme.Modules.Hom.app f W y) :=
      ConcreteCategory.congr_hom (f.mapPresheaf.naturality iW.op) y
    have hil : iTop = V.leTop := Subsingleton.elim _ _
    have hlocal : Scheme.Modules.Hom.app f V v = A.presheaf.map V.leTop.op z :=
      hnv.trans (heq.trans (congrArg (fun k : V ⟶ ⊤ => A.presheaf.map k.op z) hil))
    let S : G.Modules := nativePulledReesSymPower j (I ν) m
    let L : G.Modules := (Scheme.Modules.pullback j).obj T
    let N : G.Modules := siteTensor L S
    let Q : X.Modules := (Scheme.Modules.pushforward j).obj N
    let g := nativeGenericPointArrow G
    let e₀ : T ⊗ C ≅ siteTensor T C :=
      (SheafOfModules.tensorUnderlyingIso (R := X.sheaf) T C) ≪≫
        (TauCeti.SheafOfModules.tensorProductIso X.sheaf T C).symm
    obtain ⟨E,_,hiff⟩ := actual_native_weighted_twisted_generic_zero_iff_successor_lift j I t ν m r hr U hcover x hI hJ hreg T hT
    let q₀ : A ⟶ T ⊗ C := T ◁ cokernel.π f₀
    let q : A ⟶ Q := q₀ ≫ (e₀ ≪≫ E).hom
    have hfq₀ : f ≫ q₀ = 0 := by
      change (tensorLeft T).map f₀ ≫ (tensorLeft T).map (cokernel.π f₀) = 0
      rw [← Functor.map_comp,cokernel.condition,Functor.map_zero]
    have hfq : f ≫ q = 0 := by
      change f ≫ (q₀ ≫ (e₀ ≪≫ E).hom) = 0
      rw [← Category.assoc,hfq₀,zero_comp]
    have hzeroV : Scheme.Modules.Hom.app q V (Scheme.Modules.Hom.app f V v) = 0 := by
      have h := congrArg (fun a : B ⟶ Q => Scheme.Modules.Hom.app a V v) hfq
      exact h
    have hnv₀ : Scheme.Modules.Hom.app q V (A.presheaf.map V.leTop.op z) =
        Q.presheaf.map V.leTop.op (Scheme.Modules.Hom.app q ⊤ z) :=
      ConcreteCategory.congr_hom (q.mapPresheaf.naturality V.leTop.op) z
    have hresQ : Q.presheaf.map V.leTop.op (Scheme.Modules.Hom.app q ⊤ z) = 0 :=
      hnv₀.symm.trans ((congrArg (Scheme.Modules.Hom.app q V) hlocal.symm).trans hzeroV)
    let V' := j ⁻¹ᵁ V
    let : Nonempty V' := ⟨⟨genericPoint G,hV⟩⟩
    have hpre : g ⁻¹ᵁ V' = ⊤ := actual_native_generic_preimage_top G V'
    let qz : Γ(N,⊤) := Scheme.Modules.Hom.app q ⊤ z
    have hres : N.presheaf.map V'.leTop.op qz = 0 := hresQ
    have hgen : g.pullbackSectionsLE N ⊤ ⊤ g.preimage_top.ge qz = 0 :=
      (g.pullbackSectionsLE_map N ⊤ ⊤ g.preimage_top.ge V'.leTop hpre.ge qz).symm.trans
        ((congrArg (g.pullbackSectionsLE N V' ⊤ hpre.ge) hres).trans
          (map_zero (g.pullbackSectionsLE N V' ⊤ hpre.ge)))
    exact (hiff z).mp hgen
  · rintro ⟨y,hy,_⟩
    refine ⟨B.presheaf.germ ⊤ η (Opens.mem_top η) y,?_⟩
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ η (Opens.mem_top η) f.mapPresheaf y).trans
      (congrArg (A.presheaf.germ ⊤ η (Opens.mem_top η)) hy)

end
end EPIPaperI.ActualInitialWeightIdeals
