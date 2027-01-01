import EPIActualNativeRestrictedImage
import EPIActualNativeFrameCoefficient
import EPIActualSmallerOpenPullbackFrame
import EPIActualRegularPrincipalPullbackAffine
import EPIActualIdealTimesModuleRegularFrame

/-! Compare native actual ideal-times products under a pullback which
carries the coefficient ideal to a regular-principal ideal, tracking
the same actual inclusion in a common target module. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.SchemeActualIdealTimesModule EPI.ActualIdealTimesRegularFrame
open EPI.ActualOpenModuleFrame EPI.ActualNativeFrameCoefficient EPI.ActualNativeRestrictedImage
open EPI.ActualSmallerOpenPullbackFrame EPI.ActualRegularPrincipalPullback
open scoped AlgebraicGeometry

namespace EPI.ActualNativeRegularProductPullback
universe u
variable {X Y : Scheme.{u}}

private abbrev O (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

abbrev product {T : Scheme.{u}} (I : T.IdealSheafData) (M : T.Modules) : T.Modules :=
  (idealTimesModule I M).toSheafOfModules

abbrev productι {T : Scheme.{u}} (I : T.IdealSheafData) (M : T.Modules) : product I M ⟶ M :=
  inclusion I M

theorem actual_regular_product_has_native_coefficient {T : Scheme.{u}}
    (I : T.IdealSheafData) (M : T.Modules) (U : T.affineOpens) (a : Γ(T,U.val))
    (ha : IsRegular a) (hI : I.ideal U = Ideal.span (Set.singleton a))
    (e : O U.val.toScheme ≅ M.restrict U.val.ι) :
    ∃ eI : O U.val.toScheme ≅ (product I M).restrict U.val.ι,
      eI.hom ≫ (restrictFunctor U.val.ι).map (productι I M) =
        (O U.val.toScheme).globalSectionsSmul (U.val.topIso.inv a) ≫ e.hom := by
  obtain ⟨s,hs,hBasis⟩ := exists_actualIdealTimesModule_regular_frame I M U a ha.left hI e
  let eI := frameIso (product I M) U.val s hBasis
  let t := ambientCompatibleFrameSection M U.val e
  have he := frameHom_comp_native_restrict_map (productι I M) U.val s
  have ht : frameHom M U.val t = e.hom := ambientCompatibleFrameSection_hom M U.val e
  exact ⟨eI,he.trans ((congrArg (frameHom M U.val) hs).trans
    ((frameHom_scalar_coefficient M U.val t a).trans
      (congrArg (fun k => (O U.val.toScheme).globalSectionsSmul (U.val.topIso.inv a) ≫ k) ht)))⟩

theorem exists_native_pullback_regular_product_iso (f : X ⟶ Y) (I : Y.IdealSheafData)
    (D : X.IdealSheafData) (hD : I.comap f = D)
    (M : Y.Modules) (N : X.Modules) (k : (pullback f).obj M ≅ N)
    (hChart : ∀ (T : X.Opens) (x : T),
      ∃ (U : Y.affineOpens) (V : X.affineOpens) (_ : V.val ≤ T),
        x.val ∈ V.val ∧ V.val ≤ f ⁻¹ᵁ U.val ∧
        ∃ (a : Γ(Y,U.val)) (b : Γ(X,V.val)),
          IsRegular a ∧ I.ideal U = Ideal.span (Set.singleton a) ∧
          IsRegular b ∧ b ∈ D.ideal V ∧
          Nonempty (O U.val.toScheme ≅ M.restrict U.val.ι)) :
    ∃ e : (pullback f).obj (product I M) ≅ product D N,
      e.hom ≫ productι D N = (pullback f).map (productι I M) ≫ k.hom := by
  let l := (pullback f).map (productι I M) ≫ k.hom
  refine native_iso_of_cofinal_framed_principal_images l (productι D N) ?_
  intro T x
  obtain ⟨U,V,hVT,hV,hVU,a,b,ha,hI,hb,hbD,⟨eM⟩⟩ := hChart T x
  let aV : Γ(X,V.val) := f.appLE U.val V.val hVU a
  have haD : D.ideal V = Ideal.span (Set.singleton aV) :=
    (congrArg (fun J : X.IdealSheafData => J.ideal V) hD).symm.trans
      (actual_principal_ideal_comap_on_smaller_affine f I U V hVU a hI)
  have hbV : b ∈ Ideal.span (Set.singleton aV) :=
    (congrArg (fun J : Ideal Γ(X,V.val) => b ∈ J) haD).mp hbD
  have haV : IsRegular aV := regular_of_regular_mem_principal hb hbV
  obtain ⟨eI,heI⟩ := actual_regular_product_has_native_coefficient I M U a ha hI eM
  let eA := actualSmallerOpenPullbackFrame f U.val V.val hVU (product I M) eI
  let eP := actualSmallerOpenPullbackFrame f U.val V.val hVU M eM
  let eC := eP ≪≫ (restrictFunctor V.val.ι).mapIso k
  obtain ⟨eB,hB⟩ := actual_regular_product_has_native_coefficient D N V aV haV haD eC
  let α : Γ(V.val.toScheme,⊤) := V.val.topIso.inv aV
  have hA : eA.hom ≫ (restrictFunctor V.val.ι).map l =
      (O V.val.toScheme).globalSectionsSmul α ≫ eC.hom := by
    have hp := actualSmallerOpenPullbackFrame_scalar f U.val V.val hVU (productι I M) eI eM a heI
    change eA.hom ≫ (restrictFunctor V.val.ι).map ((pullback f).map (productι I M) ≫ k.hom) =
      (O V.val.toScheme).globalSectionsSmul α ≫ (eP.hom ≫ (restrictFunctor V.val.ι).map k.hom)
    rw [Functor.map_comp,← Category.assoc,hp,Category.assoc]
  have hα : IsRegular α := EPI.NativeSectionNaturality.regular_top V.val haV
  exact ⟨V.val,homOfLE hVT,hV,eA,eB,eC,α,α,hα,hα,hA,hB,rfl⟩

end EPI.ActualNativeRegularProductPullback
