import EPIPaperIActualInitialWeightOriginalMaximalGermSymbol
import EPIPaperINativeWeightedLineAffineIdealCoefficient
import EPIActualNativeDenseFrame
import BiranIINativeSubopenFrameIso
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Filtration

/-! Existence of a genuine greatest attained ambient weight on an
actual locally Noetherian integral total scheme X. Krull intersection
is applied to the SAME affine native line frame coefficient, where
the actual I_(νm) = I_ν^m lies in the proper ideal of the same center.
No assumed finite weight or geometric maximum. The original second
arc must separately supply these actual scheme and chart data. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace RingTheory.Sequence
open MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.ActualNativeDenseFrame
open BiranII.NativeSubopenFrameIso
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X G : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem actual_native_weighted_original_line_has_greatest_germ_weight {ι : Type v}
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
    ∃ w, P w ∧ ∀ n, w < n → ¬ P n := by
  classical
  let η : X := j (genericPoint G)
  let D : ℕ → X.Modules := fun w => T ⊗ (I w).sheaf
  let p (w : ℕ) : D w ⟶ T := (T ◁ (I w).sheafι) ≫ (ρ_ T).hom
  let P (w : ℕ) : Prop := ∃ y : (D w).presheaf.stalk η,
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat η).map (p w).mapPresheaf y =
      T.presheaf.germ ⊤ η (Opens.mem_top η) z
  let H : Antitone I := antitone_nat_of_succ_le
    (fun k => actual_native_initial_weight_successor I t ν k U hcover x hI)
  let f (a b : ℕ) (h : a ≤ b) : D b ⟶ D a := T ◁ (I b).sheafHomOfLE (H h)
  have hcomp (a b : ℕ) (h : a ≤ b) : f a b h ≫ p a = p b := by
    let O : X.Modules := 𝟙_ X.Modules
    let F : X.Modules ⥤ X.Modules := tensorLeft T
    let ia : (I a).sheaf ⟶ O := (I a).sheafι
    let ib : (I b).sheaf ⟶ O := (I b).sheafι
    let c : (I b).sheaf ⟶ (I a).sheaf := (I b).sheafHomOfLE (H h)
    have hc : c ≫ ia = ib := (I b).sheafHomOfLE_sheafι (H h)
    have he : F.map c ≫ F.map ia = F.map ib :=
      (CategoryTheory.Functor.map_comp F c ia).symm.trans
        (congrArg (fun d : (I b).sheaf ⟶ O => F.map d) hc)
    change F.map c ≫ (F.map ia ≫ (ρ_ T).hom) = F.map ib ≫ (ρ_ T).hom
    exact (Category.assoc (F.map c) (F.map ia) (ρ_ T).hom).symm.trans
      (congrArg (fun d : F.obj (I b).sheaf ⟶ F.obj O => d ≫ (ρ_ T).hom) he)
  let St : X.Modules ⥤ AddCommGrpCat.{u} :=
    Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} η
  have hmono (a b : ℕ) (h : a ≤ b) (hb : P b) : P a := by
    obtain ⟨y,hy⟩ := hb
    refine ⟨St.map (f a b h) y,?_⟩
    exact (ConcreteCategory.congr_hom ((St.map_comp (f a b h) (p a)).symm.trans
      (congrArg (fun d : D b ⟶ T => St.map d) (hcomp a b h))) y).trans hy
  have h0 : P 0 := by
    obtain ⟨E,hE⟩ := actual_native_initial_weight_zero_line_iso
      j I t ν hν U hcover x hI hJ T
    have hf0 : f 0 0 le_rfl = 𝟙 (D 0) := by
      change (tensorLeft T).map ((I 0).sheafHomOfLE le_rfl) = _
      rw [(I 0).sheafHomOfLE_refl]
      exact CategoryTheory.Functor.map_id (tensorLeft T) ((I 0).sheaf)
    have hp0 : E.hom = p 0 := (Category.id_comp E.hom).symm.trans
      ((congrArg (fun d : D 0 ⟶ D 0 => d ≫ E.hom) hf0.symm).trans (hE 0))
    let y : Γ(D 0,⊤) := Scheme.Modules.Hom.app E.inv ⊤ z
    have hy : Scheme.Modules.Hom.app (p 0) ⊤ y = z :=
      (congrArg (fun d : D 0 ⟶ T => Scheme.Modules.Hom.app d ⊤ y) hp0.symm).trans
        (congrArg (fun d : T ⟶ T => Scheme.Modules.Hom.app d ⊤ z) E.inv_hom_id)
    exact ⟨(D 0).presheaf.germ ⊤ η (Opens.mem_top η) y,
      (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ η (Opens.mem_top η) (p 0).mapPresheaf y).trans
        (congrArg (T.presheaf.germ ⊤ η (Opens.mem_top η)) hy)⟩
  have hmiss : ∃ w, ¬ P w := by
    by_contra h
    have hAll (w : ℕ) : P w := by
      by_contra hw
      exact h ⟨w,hw⟩
    obtain ⟨V,_,hηV,⟨eV⟩⟩ := hT ⊤ η (Opens.mem_top η)
    obtain ⟨W₀,hWa,hηW,hWV⟩ := exists_isAffineOpen_mem_and_subset hηV
    let W : X.affineOpens := ⟨W₀,hWa⟩
    let e := native_restricted_frame_iso T V eV W.val hWV
    let ell := ambientCompatibleFrameSection T W.val e
    let res := T.presheaf.map W.val.leTop.op
    obtain ⟨a,ha⟩ := (native_frame_top_bijective T W.val e).surjective (res z)
    let R : X.Opens → Prop := fun A => ∀ hA : A ≤ ⊤,
      Function.Injective (T.presheaf.map (homOfLE hA).op)
    have hR : R (⊤ ⊓ W.val) := fun _ =>
      restriction_injective_to_dense_open T hT W.val ⊤ ⟨η,hηW⟩
    have hInj : Function.Injective res := (show R W.val from (top_inf_eq W.val) ▸ hR) le_top
    have ha₀ : a ≠ 0 := by
      intro ha₀
      apply hz
      apply hInj
      exact (ha.symm.trans ((congrArg (fun b : Γ(X,W.val) => b • ell) ha₀).trans (zero_smul _ _))).trans
        (map_zero res.hom).symm
    let K : X.IdealSheafData := I ν
    let : Nonempty W.val := ⟨⟨η,hηW⟩⟩
    let : IsDomain Γ(X,W.val) := inferInstance
    let : IsNoetherianRing Γ(X,W.val) := IsLocallyNoetherian.component_noetherian W
    let : Nonempty (j ⁻¹ᵁ W.val) := ⟨⟨genericPoint G,hηW⟩⟩
    let : Nontrivial Γ(G,j ⁻¹ᵁ W.val) := inferInstance
    have hJ₁ : I 1 = j.ker := (actual_native_initial_weight_global_veronese
      j I t ν 0 hν U hcover x hI hJ).1
    have hK : K ≤ j.ker := hJ₁ ▸ H (show 1 ≤ ν from hν)
    have hle : K.ideal W ≤ RingHom.ker (j.app W.val).hom :=
      (hK W).trans (j.ideal_ker_le W)
    have hProper : K.ideal W ≠ ⊤ := fun he =>
      (RingHom.ker_ne_top (j.app W.val).hom) (top_unique (he ▸ hle))
    have hPow (m : ℕ) : a ∈ (K.ideal W)^m := by
      have hlift := actual_native_weighted_original_line_germ_iff_global_weight
        j I t ν hν U hcover x hI hJ hreg T hT (ν*m) z
      obtain ⟨y,hy,_⟩ := hlift.mp (hAll (ν*m))
      have hres : Scheme.Modules.Hom.app (p (ν*m)) W.val
          ((D (ν*m)).presheaf.map W.val.leTop.op y) = res z :=
        (ConcreteCategory.congr_hom ((p (ν*m)).mapPresheaf.naturality W.val.leTop.op) y).trans
          (congrArg res.hom hy)
      have hm : a ∈ (I (ν*m)).ideal W :=
        (actual_native_line_affine_ideal_coefficient_iff (I (ν*m)) T W e a).mp
          ⟨(D (ν*m)).presheaf.map W.val.leTop.op y,hres.trans ha.symm⟩
      have hV := (actual_native_initial_weight_global_veronese
        j I t ν m hν U hcover x hI hJ).2.1
      have he : (I (ν*m)).ideal W = (K.ideal W)^m :=
        (congrArg (fun J : X.IdealSheafData => J.ideal W) hV).trans
          (congrFun (Scheme.IdealSheafData.ideal_pow K m) W)
      exact he ▸ hm
    have hInf : (⨅ m : ℕ, (K.ideal W)^m) = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain _ hProper
    exact ha₀ (Ideal.mem_bot.mp (hInf ▸ Ideal.mem_iInf.mpr hPow))
  let n := Nat.find hmiss
  have hn : ¬ P n := Nat.find_spec hmiss
  have hn₀ : n ≠ 0 := fun he => hn (he.symm ▸ h0)
  obtain ⟨w,hw⟩ : ∃ w, n = w+1 := Nat.exists_eq_succ_of_ne_zero hn₀
  have hlt : w < n := hw.symm ▸ Nat.lt_succ_self w
  have hwP : P w := by
    by_contra h
    exact (Nat.find_min hmiss hlt) h
  change ∃ w, P w ∧ ∀ n, w < n → ¬ P n
  refine ⟨w,hwP,?_⟩
  intro k hk hPk
  exact hn (hmono n k (hw.symm ▸ Nat.succ_le_of_lt hk) hPk)

end
end EPIPaperI.ActualInitialWeightIdeals
