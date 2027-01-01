import EPIPaperIActualInitialWeightTwistedAmbientGermSuccessorLift

/-! The actual finite weight induction of original Lemma 3.1, for
arbitrary a≤b, including a=0. Exact ideal inclusions, their native
tensor maps, stalk monomorphisms, and global sections are unchanged.
Generic membership in the b-th ideal gives a unique section in the
b-th ideal globally, including the crossing point. -/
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

theorem actual_native_weighted_twisted_ambient_germ_iff_finite_weight_lift {ι : Type v}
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
    (a b : ℕ) (hab : a ≤ b) :
    let H : Antitone I := antitone_nat_of_succ_le
      (fun k => actual_native_initial_weight_successor I t ν k U hcover x hI)
    let A : X.Modules := T ⊗ (I a).sheaf
    let B : X.Modules := T ⊗ (I b).sheaf
    let f : B ⟶ A := T ◁ (I b).sheafHomOfLE (H hab)
    let η := j (genericPoint G)
    ∀ z : Γ(A,⊤),
      (∃ y : B.presheaf.stalk η,
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat η).map f.mapPresheaf y =
          A.presheaf.germ ⊤ η (Opens.mem_top η) z) ↔
      ∃! y : Γ(B,⊤), Scheme.Modules.Hom.app f ⊤ y = z := by
  let H : Antitone I := antitone_nat_of_succ_le
    (fun k => actual_native_initial_weight_successor I t ν k U hcover x hI)
  let D : ℕ → X.Modules := fun k => T ⊗ (I k).sheaf
  let f (k l : ℕ) (h : k ≤ l) : D l ⟶ D k := T ◁ (I l).sheafHomOfLE (H h)
  let η : X := j (genericPoint G)
  let St : X.Modules ⥤ AddCommGrpCat.{u} :=
    Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} η
  let fs (k l : ℕ) (h : k ≤ l) : (D l).presheaf.stalk η → (D k).presheaf.stalk η :=
    fun y => St.map (f k l h) y
  have hframe (x₀ : X) : ∃ W : X.Opens, x₀ ∈ W ∧
      Nonempty (SheafOfModules.unit W.toScheme.ringCatSheaf ≅ T.restrict W.ι) := by
    obtain ⟨W,_,hx,e⟩ := hT ⊤ x₀ (Opens.mem_top x₀)
    exact ⟨W,hx,e⟩
  choose W hx e using hframe
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X T :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mpr
      ⟨X,W,IsOpenCover.mk (top_unique fun x₀ _ => Opens.mem_iSup.mpr ⟨x₀,hx x₀⟩),e⟩
  let : T.IsLocallyFree := inferInstance
  let : T.IsFiniteType := inferInstance
  have hfId (k : ℕ) : f k k le_rfl = 𝟙 (D k) := by
    change (tensorLeft T).map ((I k).sheafHomOfLE le_rfl) = _
    rw [(I k).sheafHomOfLE_refl]
    exact CategoryTheory.Functor.map_id (tensorLeft T) ((I k).sheaf)
  have hfComp (k l n : ℕ) (hkl : k ≤ l) (hln : l ≤ n) :
      f l n hln ≫ f k l hkl = f k n (hkl.trans hln) := by
    change (tensorLeft T).map ((I n).sheafHomOfLE (H hln)) ≫
      (tensorLeft T).map ((I l).sheafHomOfLE (H hkl)) =
        (tensorLeft T).map ((I n).sheafHomOfLE (H (hkl.trans hln)))
    rw [← Functor.map_comp,(I n).sheafHomOfLE_comp (H hln) (H hkl)]
  have hfMono (k l : ℕ) (hkl : k ≤ l) : Mono (f k l hkl) := by
    let f₀ : (I l).sheaf ⟶ (I k).sheaf := (I l).sheafHomOfLE (H hkl)
    let : Mono f₀ := by
      change Mono ((I l).sheafHomOfLE (H hkl))
      infer_instance
    exact (Scheme.Modules.shortExact_map_tensorLeft T (TauCeti.cokernelSequence_shortExact f₀)).mono_f
  have hfInj (k l : ℕ) (hkl : k ≤ l) (V : X.Opens) :
      Function.Injective (Scheme.Modules.Hom.app (f k l hkl) V) := by
    let : Mono (f k l hkl) := hfMono k l hkl
    exact (ModuleCat.mono_iff_injective ((sectionsFunctor V).map (f k l hkl))).mp
      ((sectionsFunctor V).map_mono (f k l hkl))
  have hsInj (k l : ℕ) (hkl : k ≤ l) : Function.Injective (fs k l hkl) :=
    TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
      (f := (f k l hkl).mapPresheaf) (fun V => hfInj k l hkl V) η
  have hsComp (k l n : ℕ) (hkl : k ≤ l) (hln : l ≤ n) (y : (D n).presheaf.stalk η) :
      fs k l hkl (fs l n hln y) = fs k n (hkl.trans hln) y := by
    have h := (St.map_comp (f l n hln) (f k l hkl)).symm.trans
      (congrArg (fun α : D n ⟶ D k => St.map α) (hfComp k l n hkl hln))
    exact ConcreteCategory.congr_hom h y
  have hstep (k : ℕ) : ∀ z : Γ(D k,⊤),
      (∃ y : (D (k+1)).presheaf.stalk η,
        fs k (k+1) (Nat.le_succ k) y = (D k).presheaf.germ ⊤ η (Opens.mem_top η) z) ↔
      ∃! y : Γ(D (k+1),⊤), Scheme.Modules.Hom.app (f k (k+1) (Nat.le_succ k)) ⊤ y = z := by
    have h := actual_native_weighted_twisted_ambient_germ_iff_successor_lift
      j I t ν (k/ν) (k%ν) (Nat.mod_lt k hν) U hcover x hI hJ hreg T hT
    let P (n : ℕ) : Prop := ∀ z : Γ(D n,⊤),
      (∃ y : (D (n+1)).presheaf.stalk η,
        fs n (n+1) (Nat.le_succ n) y = (D n).presheaf.germ ⊤ η (Opens.mem_top η) z) ↔
      ∃! y : Γ(D (n+1),⊤), Scheme.Modules.Hom.app (f n (n+1) (Nat.le_succ n)) ⊤ y = z
    have hP : P (ν*(k/ν)+k%ν) := h
    exact Eq.mp (congrArg P (Nat.div_add_mod k ν)) hP
  change ∀ z : Γ(D a,⊤),
    (∃ y : (D b).presheaf.stalk η, fs a b hab y =
      (D a).presheaf.germ ⊤ η (Opens.mem_top η) z) ↔
    ∃! y : Γ(D b,⊤), Scheme.Modules.Hom.app (f a b hab) ⊤ y = z
  intro z
  have hExists : ∀ n (han : a ≤ n) (y : (D n).presheaf.stalk η),
      fs a n han y = (D a).presheaf.germ ⊤ η (Opens.mem_top η) z →
      ∃ y' : Γ(D n,⊤), Scheme.Modules.Hom.app (f a n han) ⊤ y' = z := by
    intro n han
    induction n, han using Nat.le_induction with
    | base =>
      intro _ _
      exact ⟨z,congrArg (fun α : D a ⟶ D a => Scheme.Modules.Hom.app α ⊤ z) (hfId a)⟩
    | succ k hak ih =>
      intro y hy
      let hk := Nat.le_succ k
      let yₖ := fs k (k+1) hk y
      have hyₖ : fs a k hak yₖ = (D a).presheaf.germ ⊤ η (Opens.mem_top η) z :=
        (hsComp a k (k+1) hak hk y).trans hy
      obtain ⟨zₖ,hzₖ⟩ := ih yₖ hyₖ
      have hgr : fs a k hak ((D k).presheaf.germ ⊤ η (Opens.mem_top η) zₖ) =
          (D a).presheaf.germ ⊤ η (Opens.mem_top η) z :=
        (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ η (Opens.mem_top η)
          (f a k hak).mapPresheaf zₖ).trans
          (congrArg ((D a).presheaf.germ ⊤ η (Opens.mem_top η)) hzₖ)
      have hmem : fs k (k+1) hk y = (D k).presheaf.germ ⊤ η (Opens.mem_top η) zₖ :=
        hsInj a k hak (hyₖ.trans hgr.symm)
      obtain ⟨zn,hn,_⟩ := (hstep k zₖ).mp ⟨y,hmem⟩
      have hcomp : Scheme.Modules.Hom.app (f a (k+1) (Nat.le_succ_of_le hak)) ⊤ zn =
          Scheme.Modules.Hom.app (f a k hak) ⊤ (Scheme.Modules.Hom.app (f k (k+1) hk) ⊤ zn) :=
        congrArg (fun α : D (k+1) ⟶ D a => Scheme.Modules.Hom.app α ⊤ zn)
          (hfComp a k (k+1) hak hk).symm
      exact ⟨zn,hcomp.trans ((congrArg (Scheme.Modules.Hom.app (f a k hak) ⊤) hn).trans hzₖ)⟩
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z',hz'⟩ := hExists b hab y hy
    exact ⟨z',hz',fun y' hy' => hfInj a b hab ⊤ (hy'.trans hz'.symm)⟩
  · rintro ⟨y,hy,_⟩
    refine ⟨(D b).presheaf.germ ⊤ η (Opens.mem_top η) y,?_⟩
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ η (Opens.mem_top η)
      (f a b hab).mapPresheaf y).trans
      (congrArg ((D a).presheaf.germ ⊤ η (Opens.mem_top η)) hy)

end
end EPIPaperI.ActualInitialWeightIdeals
