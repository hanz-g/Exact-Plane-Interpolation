import BiranIINativeOpenRestrictionExact
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

/-! An actual power of a closed rational point ideal sees a split
extension of two lines. The extension is split over an affine
neighbourhood of the marked point and then pulled back to its precise
closed thickening, rather than applying flat-pullback exactness to a
nonflat closed immersion. -/
namespace EPI.NativeSpatialPointLineExtension
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open BiranII.NativeOpenRestrictionExact
open scoped AlgebraicGeometry MonoidalCategory
universe u

theorem actual_native_spatial_point_power_line_extension_split
    (k : Type u) [Field k] {X : Scheme.{u}}
    (p : Spec (.of k) ⟶ X) [IsClosedImmersion p]
    (n : ℕ) (hn : n ≠ 0)
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₁]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃] :
    let J := p.ker ^ n
    let F := Scheme.Modules.pullback J.subschemeι
    Nonempty ((S.map F).Splitting) ∧
      Nonempty (SheafOfModules.unit J.subscheme.ringCatSheaf ≅ F.obj S.X₁) ∧
      Nonempty (SheafOfModules.unit J.subscheme.ringCatSheaf ≅ F.obj S.X₃) := by
  let J := p.ker ^ n
  let c := J.subschemeι
  obtain ⟨U,hU,hxU,⟨e₁⟩,⟨e₃⟩⟩ :=
    Scheme.Modules.exists_isAffineOpen_mem_trivializations S.X₁ S.X₃
      (p (⊥ : PrimeSpectrum k))
  let : IsAffine U.toScheme := hU
  have hRange : Set.range c = Set.range p := by
    change Set.range J.subschemeι = Set.range p
    rw [range_subschemeι, (p.ker).support_pow n hn, Scheme.Hom.support_ker,
      p.isClosedEmbedding.isClosed_range.closure_eq]
  have hUrange : Set.range c ⊆ Set.range U.ι := by
    intro x hx
    rw [hRange] at hx
    obtain ⟨y,rfl⟩ := hx
    have hy : y = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    exact ⟨⟨p y,by rw [hy]; exact hxU⟩,rfl⟩
  let b := IsOpenImmersion.lift U.ι c hUrange
  have hb : b ≫ U.ι = c := IsOpenImmersion.lift_fac _ _ _
  let R := Scheme.Modules.restrictFunctor U.ι
  let SU := S.map R
  have hSU : SU.ShortExact :=
    actual_native_open_restriction_shortExact U.ι S hS
  let : S.X₁.IsQuasicoherent := inferInstance
  let : S.X₃.IsQuasicoherent := inferInstance
  let : S.X₂.IsQuasicoherent :=
    (Scheme.Modules.isQuasicoherent X).prop_X₂_of_shortExact hS inferInstance inferInstance
  let : (R.obj S.X₂).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor U.ι S.X₂
  let : (R.obj S.X₃).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor U.ι S.X₃
  let : Epi (R.map S.g) := hSU.epi_g
  have hg : Function.Surjective ((R.map S.g).app ⊤) :=
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen (R.map S.g) ⊤
      (isAffineOpen_top U.toScheme)
  let e₃' : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ R.obj S.X₃ := e₃
  obtain ⟨w,hw⟩ := Scheme.Modules.exists_unitHom_comp_eq_of_surjective_app_top hg e₃'.hom
  let s : SU.X₃ ⟶ SU.X₂ := e₃'.inv ≫ w
  have hs : s ≫ SU.g = 𝟙 _ := by
    change (e₃'.inv ≫ w) ≫ R.map S.g = 𝟙 (R.obj S.X₃)
    calc
      _ = e₃'.inv ≫ (w ≫ R.map S.g) := Category.assoc e₃'.inv w (R.map S.g)
      _ = e₃'.inv ≫ e₃'.hom := congrArg
        (fun f : SheafOfModules.unit U.toScheme.ringCatSheaf ⟶ R.obj S.X₃ => e₃'.inv ≫ f) hw
      _ = _ := e₃'.inv_hom_id
  let spl : SU.Splitting :=
    ShortComplex.Splitting.ofExactOfSection SU hSU.exact s hs hSU.mono_f
  let F := Scheme.Modules.pullback b
  let G := Scheme.Modules.pullback c
  let t : R ⋙ F ≅ G :=
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback U.ι) F ≪≫
      Scheme.Modules.pullbackComp b U.ι ≪≫ Scheme.Modules.pullbackCongr hb
  let spl' : (S.map (R ⋙ F)).Splitting := spl.map F
  let spl'' : (S.map G).Splitting := spl'.ofIso (S.mapNatIso t)
  exact ⟨⟨spl''⟩,
    ⟨(Scheme.Modules.pullbackObjUnitIso b).symm ≪≫ F.mapIso e₁ ≪≫ t.app S.X₁⟩,
    ⟨(Scheme.Modules.pullbackObjUnitIso b).symm ≪≫ F.mapIso e₃ ≪≫ t.app S.X₃⟩⟩

end
end EPI.NativeSpatialPointLineExtension
