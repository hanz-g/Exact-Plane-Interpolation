import EPIPaperIActualInitialWeightTwistedRemainderProjectionIso
import EPIPaperIActualInitialWeightTwistedSymbolGenericInjection
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import BiranIINativeTwoOpenSectionLift

/-! The original Lemma 3.1 lower-symbol step: a global weighted section
whose actual twisted lower symbol vanishes at the generic point lies
in the actual successor ideal. The lift is unique on the entire
ambient scheme. The same chosen comparison retains the original
numerator readback on every open. The invertible sheaf property is
deduced from the actual cofinal rank-one frames, not assumed. -/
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

theorem actual_native_weighted_twisted_generic_zero_iff_successor_lift {ι : Type v}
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
      ∀ z : Γ(T ⊗ A,⊤),
        g.pullbackSectionsLE N ⊤ ⊤ g.preimage_top.ge
          (show Γ(N,⊤) from Scheme.Modules.Hom.app (e₀ ≪≫ E).hom ⊤
            (Scheme.Modules.Hom.app (T ◁ cokernel.π f) ⊤ z)) = 0 ↔
        ∃! y : Γ(T ⊗ B,⊤), Scheme.Modules.Hom.app (T ◁ f) ⊤ y = z := by
  let hB := actual_native_initial_weight_successor I t ν (ν*m+r) U hcover x hI
  let A : X.Modules := (I (ν*m+r)).sheaf
  let B : X.Modules := (I (ν*m+r+1)).sheaf
  let f : B ⟶ A := (I (ν*m+r+1)).sheafHomOfLE hB
  let C : X.Modules := cokernel f
  let S : G.Modules := nativePulledReesSymPower j (I ν) m
  let L : G.Modules := (Scheme.Modules.pullback j).obj T
  let N : G.Modules := siteTensor L S
  let Q : X.Modules := (Scheme.Modules.pushforward j).obj N
  let g := nativeGenericPointArrow G
  let e₀ : T ⊗ C ≅ siteTensor T C :=
    (SheafOfModules.tensorUnderlyingIso (R := X.sheaf) T C) ≪≫
      (TauCeti.SheafOfModules.tensorProductIso X.sheaf T C).symm
  obtain ⟨E,hE⟩ := actual_native_weighted_twisted_sym_remainder_iso j I t ν m r hr U hcover x hI hJ hreg T hT
  refine ⟨E,hE,?_⟩
  let E' : T ⊗ C ≅ Q := e₀ ≪≫ E
  have hframe (x₀ : X) : ∃ W : X.Opens, x₀ ∈ W ∧
      Nonempty (SheafOfModules.unit W.toScheme.ringCatSheaf ≅ T.restrict W.ι) := by
    obtain ⟨W,_,hx,e⟩ := hT ⊤ x₀ (Opens.mem_top x₀)
    exact ⟨W,hx,e⟩
  choose W hx e using hframe
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X T :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mpr
      ⟨X,W,IsOpenCover.mk (top_unique fun x₀ _ => Opens.mem_iSup.mpr ⟨x₀,hx x₀⟩),e⟩
  let : T.IsQuasicoherent := inferInstance
  let : T.IsLocallyFree := inferInstance
  let : T.IsFiniteType := inferInstance
  have hν : 0 < ν := (Nat.zero_le r).trans_lt hr
  have hK (i : ι) : (I ν).ideal (U i) =
      Ideal.span ({x i,(X.presheaf.map (U i).val.leTop.op t)^ν} : Set Γ(X,(U i).val)) := by
    rw [hI i ν]
    simpa only [Nat.mul_one,pow_one] using
      initialWeightIdeal_block_power_eq (x i) (X.presheaf.map (U i).val.leTop.op t) ν 1
  let ρ := g.pullbackSectionsLE N ⊤ ⊤ g.preimage_top.ge
  have hρ : Function.Injective ρ :=
    actual_native_weighted_twisted_symmetric_symbol_generic_injective
      j (I ν) t ν m hν U hcover x hK hJ hreg T hT
  let : Mono f := by
    change Mono ((I (ν*m+r+1)).sheafHomOfLE hB)
    infer_instance
  let ST := (ShortComplex.cokernelSequence f).map (tensorLeft T)
  have hST : ST.ShortExact := Scheme.Modules.shortExact_map_tensorLeft T
    (TauCeti.cokernelSequence_shortExact f)
  let : Mono ST.f := hST.mono_f
  let fT : T ⊗ B ⟶ T ⊗ A := T ◁ f
  let pT : T ⊗ A ⟶ T ⊗ C := T ◁ cokernel.π f
  have hΓ : Function.Exact (Scheme.Modules.Hom.app fT ⊤) (Scheme.Modules.Hom.app pT ⊤) :=
    native_sections_exact_of_mono_exact ST hST.exact ⊤
  have hfT : Function.Injective (Scheme.Modules.Hom.app fT ⊤) := by
    let : Mono fT := hST.mono_f
    exact (ModuleCat.mono_iff_injective ((sectionsFunctor (⊤ : X.Opens)).map fT)).mp
      ((sectionsFunctor (⊤ : X.Opens)).map_mono fT)
  let eT := Scheme.Modules.Hom.app E'.hom (⊤ : X.Opens)
  have heT : Function.Injective eT :=
    (ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app E'.hom (⊤ : X.Opens))).injective
  have he0 : eT 0 = 0 := (E'.hom.val.app (op (⊤ : X.Opens))).hom.map_zero
  intro z
  change ρ (eT (Scheme.Modules.Hom.app pT ⊤ z)) = 0 ↔
    ∃! y : Γ(T ⊗ B,⊤), Scheme.Modules.Hom.app fT ⊤ y = z
  constructor
  · intro hz
    have hez : eT (Scheme.Modules.Hom.app pT ⊤ z) = 0 :=
      hρ (hz.trans (map_zero ρ).symm)
    have hpz : Scheme.Modules.Hom.app pT ⊤ z = 0 := heT (hez.trans he0.symm)
    obtain ⟨y,hy⟩ := (hΓ z).mp hpz
    exact ⟨y,hy,fun y' hy' => hfT (hy'.trans hy.symm)⟩
  · rintro ⟨y,hy,_⟩
    have hpz : Scheme.Modules.Hom.app pT ⊤ z = 0 := (hΓ z).mpr ⟨y,hy⟩
    exact (congrArg (fun a => ρ (eT a)) hpz).trans
      ((congrArg ρ he0).trans (map_zero ρ))

end
end EPIPaperI.ActualInitialWeightIdeals
