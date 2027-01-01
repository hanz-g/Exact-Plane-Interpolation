import EPIPaperISexticOriginalCobleActualABranchRationalOpenSection

/-! Native principal refinements on the literal Γ_A. Regular germ corrections
can be read on an arbitrarily small physical neighborhood. On any nonempty
principal open equality of sections is detected by the same genuine generic map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev A := CommRingCat.of (SrcA K)
private abbrev L := CommRingCat.of (RatFunc K)
private abbrev X := Spec (A K)
private abbrev D (a : SrcA K) : (X K).Opens := PrimeSpectrum.basicOpen a
private abbrev R := literalRatPointSource K

def originalCobleActualGammaA_principal_generic (d : SrcA K) (hd : d ≠ 0) :
    Spec (L K) ⟶ (D K d).toScheme :=
  let T := CommRingCat.of (Localization.Away d)
  let h : IsUnit (R K d) := isUnit_iff_ne_zero.mpr fun e =>
    hd ((literalRatPointSource_injective K) (e.trans (map_zero (R K)).symm))
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (S := ↥T) (g := R K) d h)) ≫
    (basicOpenIsoSpecAway (R := A K) d).inv

theorem originalCobleActualGammaA_principal_generic_over (d : SrcA K) (hd : d ≠ 0) :
    originalCobleActualGammaA_principal_generic K d hd ≫ (D K d).ι =
      Spec.map (CommRingCat.ofHom (R K)) := by
  let T := CommRingCat.of (Localization.Away d)
  let h : IsUnit (R K d) := isUnit_iff_ne_zero.mpr fun e =>
    hd ((literalRatPointSource_injective K) (e.trans (map_zero (R K)).symm))
  let f := CommRingCat.ofHom (IsLocalization.Away.lift (S := ↥T) (g := R K) d h)
  let ι : A K ⟶ T := CommRingCat.ofHom (algebraMap (SrcA K) (↥T))
  let e := basicOpenIsoSpecAway (R := A K) d
  have hLeg : e.inv ≫ (D K d).ι = Spec.map ι :=
    (congrArg (fun k => e.inv ≫ k) (basicOpenIsoSpecAway_hom_SpecMap (R := A K) d).symm).trans
      (e.inv_hom_id_assoc _)
  have hRing : ι ≫ f = CommRingCat.ofHom (R K) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (IsLocalization.Away.lift_eq (S := ↥T) (g := R K) d h)
  change (Spec.map f ≫ e.inv) ≫ (D K d).ι = _
  exact (Category.assoc _ _ _).trans ((congrArg (fun k => Spec.map f ≫ k) hLeg).trans
    ((Spec.map_comp ι f).symm.trans (congrArg Spec.map hRing)))

theorem originalCobleActualGammaA_principal_generic_injective (d : SrcA K) (hd : d ≠ 0) :
    Function.Injective ((originalCobleActualGammaA_principal_generic K d hd).appTop.hom) := by
  let T := CommRingCat.of (Localization.Away d)
  let h : IsUnit (R K d) := isUnit_iff_ne_zero.mpr fun e =>
    hd ((literalRatPointSource_injective K) (e.trans (map_zero (R K)).symm))
  let f : T →+* RatFunc K := IsLocalization.Away.lift (S := ↥T) (g := R K) d h
  let a : T ⟶ L K := CommRingCat.ofHom f
  let e := basicOpenIsoSpecAway (R := A K) d
  let g := originalCobleActualGammaA_principal_generic K d hd
  have hF : Function.Injective f := IsLocalization.injective_of_map_algebraMap_zero
      (M := Submonoid.powers d) (S := ↥T) f (by
    intro z hz
    have hz' : R K z = 0 :=
      (IsLocalization.Away.lift_eq (S := ↥T) (g := R K) d h z).symm.trans hz
    exact (congrArg (algebraMap (SrcA K) (↥T))
      ((literalRatPointSource_injective K) (hz'.trans (map_zero (R K)).symm))).trans (map_zero _))
  have hG : g ≫ e.hom = Spec.map a := (Category.assoc _ _ _).trans (by
    rw [e.inv_hom_id,Category.comp_id])
  have hRead : e.hom.appTop ≫ g.appTop ≫ (Scheme.ΓSpecIso (L K)).hom =
      (Scheme.ΓSpecIso T).hom ≫ a := by
    rw [← Category.assoc,← Scheme.Hom.comp_appTop,hG]
    exact Scheme.ΓSpecIso_naturality a
  intro x y hxy
  have hread (z : Γ((D K d).toScheme,⊤)) :
      (Scheme.ΓSpecIso (L K)).hom (g.appTop z) =
        f ((Scheme.ΓSpecIso T).hom (e.inv.appTop z)) := by
    have hz := ConcreteCategory.congr_hom hRead (e.inv.appTop z)
    have he : e.inv.appTop ≫ e.hom.appTop = 𝟙 _ :=
      (Scheme.Hom.comp_appTop e.hom e.inv).symm.trans
        ((congrArg Scheme.Hom.appTop e.hom_inv_id).trans Scheme.Hom.id_appTop)
    exact (congrArg (fun q => (Scheme.ΓSpecIso (L K)).hom (g.appTop q))
      (ConcreteCategory.congr_hom he z)).symm.trans hz
  have hxy' : f ((Scheme.ΓSpecIso T).hom (e.inv.appTop x)) =
      f ((Scheme.ΓSpecIso T).hom (e.inv.appTop y)) :=
    (hread x).symm.trans ((congrArg (Scheme.ΓSpecIso (L K)).hom hxy).trans (hread y))
  have hh := hF hxy'
  have hInv := (ConcreteCategory.injective_of_mono_of_preservesPullback (Scheme.ΓSpecIso T).hom) hh
  have he : e.inv.appTop ≫ e.hom.appTop = 𝟙 _ :=
    (Scheme.Hom.comp_appTop e.hom e.inv).symm.trans
      ((congrArg Scheme.Hom.appTop e.hom_inv_id).trans Scheme.Hom.id_appTop)
  exact (ConcreteCategory.congr_hom he x).symm.trans
    ((congrArg e.hom.appTop hInv).trans (ConcreteCategory.congr_hom he y))

variable [CharZero K] [IsAlgClosed K]

theorem originalCobleActualGammaA_branch_has_cofinal_rational_section
    (j : ActualE0BranchIndex) (V : (X K).Opens) (hV : originalCobleActualABranchPrime K j ∈ V)
    (e : Localization.AtPrime (originalCobleActualABranchPrime K j).asIdeal) :
    ∃ (d : SrcA K) (hd : d ≠ 0), originalCobleActualABranchPrime K j ∈ D K d ∧ D K d ≤ V ∧
      ∃ s : Γ((D K d).toScheme,⊤),
        (Scheme.ΓSpecIso (L K)).hom
          ((originalCobleActualGammaA_principal_generic K d hd).appTop s) =
            originalCobleActualABranchGermRational K j e := by
  obtain ⟨d,hd,g,s,hg,hs⟩ := originalCobleActualABranch_rational_has_section_on_basicOpen K j e
  let q := originalCobleActualABranchPrime K j
  let U := D K d ⊓ V
  have hu : q ∈ U := ⟨hd,hV⟩
  obtain ⟨_,⟨b,rfl⟩,hb,hBU⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := SrcA K)).exists_subset_of_mem_open hu U.isOpen
  have hb₀ : b ≠ 0 := fun h => (PrimeSpectrum.mem_basicOpen b q).mp hb
    ((congrArg (fun z : SrcA K => z ∈ q.asIdeal) h).mpr q.asIdeal.zero_mem)
  let W := D K b
  let i := (X K).homOfLE (show W ≤ D K d from hBU.trans inf_le_left)
  let f := originalCobleActualGammaA_principal_generic K b hb₀
  have hEq : f ≫ i = g := by
    apply (cancel_mono (D K d).ι).mp
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun k => f ≫ k) (Scheme.homOfLE_ι _ _)).trans
        ((originalCobleActualGammaA_principal_generic_over K b hb₀).trans hg.symm))
  have hMap : i.appTop ≫ f.appTop = g.appTop :=
    (Scheme.Hom.comp_appTop f i).symm.trans (congrArg Scheme.Hom.appTop hEq)
  exact ⟨b,hb₀,hb,hBU.trans inf_le_right,i.appTop s,
    (congrArg (Scheme.ΓSpecIso (L K)).hom (ConcreteCategory.congr_hom hMap s)).trans hs⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
