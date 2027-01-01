import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits

/-! Finite-extension descent input for original Paper II Prop 2.1:
every actual closed ideal on the field-extension of the original
projective scheme is the base ideal of finitely many sections of
the pullback of ONE actual power of an ample line on the original
scheme. This retains the entire scheme-theoretic ideal, not merely
its support or a newly chosen ambient polynomial model. -/
namespace BiranII.NativeOriginalGeometricIdealBaseEquations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_geometric_ideal_base_equations
    (F K : Type u) [Field F] [Field K] [Algebra F K]
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of F))] [X.IsProjectiveOver F]
    (I : (pullback (X ↘ Spec (CommRingCat.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))).IdealSheafData) :
    let f := pullback.fst (X ↘ Spec (CommRingCat.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))
    ∃ A : InvertibleSheaf X, (LineBundleClass.mk A).IsAmple ∧
      ∃ (n m : ℕ)
        (s : Fin m → Γ(((InvertibleSheaf.pullback f).obj (TauCeti.tensorPow A n)).obj,⊤)),
      ((InvertibleSheaf.pullback f).obj (TauCeti.tensorPow A n)).baseIdeal s = I := by
  intro f
  let r := X ↘ Spec (CommRingCat.of F)
  let a := Spec.map (CommRingCat.ofHom (algebraMap F K))
  let Y := pullback r a
  let g := pullback.snd r a
  let _ : IsProper r := inferInstanceAs (IsProper (X ↘ Spec (CommRingCat.of F)))
  let _ : IsProper g := inferInstanceAs (IsProper (pullback.snd r a))
  let _ : IsNoetherian Y := isNoetherian_of_finiteType g
  let _ : IsAffineHom a := isAffineHom_of_isAffine a
  let _ : IsAffineHom f := (AlgebraicGeometry.isAffineHom_isStableUnderBaseChange :
      MorphismProperty.IsStableUnderBaseChange (@IsAffineHom)).of_isPullback
        (IsPullback.of_hasPullback r a).flip (inferInstanceAs (IsAffineHom a))
  let _ : I.sheaf.IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian I.sheaf).isFinitePresentation
  obtain ⟨A,hA⟩ := Scheme.IsProjectiveOver.exists_isAmple F X
  let A' := (InvertibleSheaf.pullback f).obj A
  have hA' : (LineBundleClass.mk A').IsAmple := by
    change (LineBundleClass.mk ((InvertibleSheaf.pullback f).obj A)).IsAmple
    rw [← LineBundleClass.pullback_mk]
    exact hA.pullback f
  obtain ⟨n,hn⟩ := I.sheaf.exists_epi_biproduct_of_isAmple A' hA'
  let T := (InvertibleSheaf.pullback f).obj (TauCeti.tensorPow A n)
  have hT : LineBundleClass.mk T.dual = (LineBundleClass.mk A' ^ n)⁻¹ := by
    rw [← LineBundleClass.inv_mk]
    congr 1
    change LineBundleClass.mk ((InvertibleSheaf.pullback f).obj (TauCeti.tensorPow A n)) =
      LineBundleClass.mk ((InvertibleSheaf.pullback f).obj A) ^ n
    rw [← LineBundleClass.pullback_mk,LineBundleClass.mk_tensorPow,
      LineBundleClass.pullback_pow,LineBundleClass.pullback_mk]
  obtain ⟨m,p,hp⟩ := hn n le_rfl T.dual hT
  let P : Y.Modules := ⨁ fun _ : Fin m => T.dual.obj
  let _ : Epi p := hp
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y T.dual.obj := T.dual.property
  let _ : P.IsQuasicoherent :=
    isQuasicoherent_of_isColimit (K := Discrete.functor (fun _ : Fin m => T.dual.obj))
      (fun _ => inferInstanceAs T.dual.obj.IsQuasicoherent) (biproduct.isColimit _)
  let φ : P ⟶ 𝟙_ Y.Modules := p ≫ I.sheafι
  have hφ : φ.imageIdealSheaf = I := by
    refine le_antisymm (φ.imageIdealSheaf_le_of_factor I p rfl) ?_
    intro U x hx
    have hxs : x ∈ I.sections U := (I.sections_eq_ideal U).symm ▸ hx
    obtain ⟨z,hz⟩ := p.app_surjective_of_epi_of_isAffineOpen U U.property (I.sectionMk x hxs)
    rw [Hom.imageIdealSheaf_ideal,Hom.mem_imageIdeal]
    refine ⟨z,?_⟩
    change I.sheafι.app U (p.app U z) = x
    rw [hz,I.sheafι_app_sectionMk]
  let s (i : Fin m) : Γ(T.obj,⊤) :=
    T.evaluationEquiv.symm (biproduct.ι (fun _ : Fin m => T.dual.obj) i ≫ φ)
  have hSum : φ.imageIdealSheaf =
      ⨆ i : Fin m, (biproduct.ι (fun _ : Fin m => T.dual.obj) i ≫ φ).imageIdealSheaf :=
    Hom.imageIdealSheaf_eq_iSup_of_isColimit φ (biproduct.isColimit _)
  refine ⟨A,hA,n,m,s,?_⟩
  change T.baseIdeal s = I
  rw [← hφ,hSum]
  unfold InvertibleSheaf.baseIdeal
  refine iSup_congr fun i => ?_
  change T.zeroIdealSheaf
      (T.evaluationEquiv.symm (biproduct.ι (fun _ : Fin m => T.dual.obj) i ≫ φ)) =
    (biproduct.ι (fun _ : Fin m => T.dual.obj) i ≫ φ).imageIdealSheaf
  rw [InvertibleSheaf.zeroIdealSheaf_def,Equiv.apply_symm_apply]
  rfl

end
end BiranII.NativeOriginalGeometricIdealBaseEquations
