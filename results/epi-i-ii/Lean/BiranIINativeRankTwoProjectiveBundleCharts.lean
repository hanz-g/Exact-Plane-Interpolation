import BiranIINativeHirzebruchSmoothRuling
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction

/-! A genuine rank-two projective bundle has actual Cartesian
P¹-charts over a basis of affine opens. The bases are extracted
from the actual vector bundle, on every affine subopen of the
chosen local trivializations. The comparison preserves the exact
coefficient projection and the native map to the total space. -/
namespace BiranII.NativeRankTwoProjectiveBundleCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeProjectiveBundleAffineChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_fixed_rank_two_affine_bases
    {P : Scheme.{u}} (E : FiniteLocallyFreeSheaf.FixedRank P 2) :
    ∃ C : P → P.Opens, (⨆ x,C x) = ⊤ ∧
      ∀ (x : P) (V : P.affineOpens), V.val ≤ C x →
        Nonempty (Module.Basis (Fin 2) Γ(P,V.val)
          ((Scheme.Modules.sectionsFunctor V.val).obj (nativeFixedRankQuasicoherent E).obj)) := by
  classical
  let F := nativeFixedRankQuasicoherent E
  have h (x : P) : ∃ U : P.Opens, x ∈ U ∧
      ∀ V : P.affineOpens, V.val ≤ U →
        Nonempty (Module.Basis (Fin 2) Γ(P,V.val)
          ((Scheme.Modules.sectionsFunctor V.val).obj F.obj)) := by
    obtain ⟨ι,hfin,hCard,U,hx,t,ht⟩ := E.obj.exists_bijective_linearCombination x
    let _ : Fintype ι := hfin
    let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq (hCard.trans (E.rank_apply x))
    refine ⟨U,hx,fun V hV => ?_⟩
    let w : V.val ⟶ U := homOfLE hV
    let q : (ι → Γ(P,V.val)) →ₗ[Γ(P,V.val)] Γ(E.obj.obj,V.val) :=
      Fintype.linearCombination Γ(P,V.val) (fun i => E.obj.obj.presheaf.map w.op (t i))
    let b : Module.Basis ι Γ(P,V.val) ((Scheme.Modules.sectionsFunctor V.val).obj F.obj) :=
      Module.Basis.ofEquivFun (LinearEquiv.ofBijective q (ht V.val w)).symm
    exact ⟨b.reindex e⟩
  choose C hx hC using h
  exact ⟨C,top_unique (fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩),hC⟩

theorem actual_native_rank_two_projective_bundle_cartesian_chart
    {P : Scheme.{u}} (F : QuasicoherentSheaf P)
    (V : P.affineOpens)
    (b : Module.Basis (Fin 2) Γ(P,V.val)
      ((Scheme.Modules.sectionsFunctor V.val).obj F.obj)) :
    ∃ j : projectiveLine Γ(P,V.val) ⟶ projectiveBundle P F.obj,
      IsPullback (TauCeti.SymmetricAlgebra.projToSpec Γ(P,V.val) (Fin 2 → Γ(P,V.val))) j
        V.property.fromSpec (projectiveBundle.projection P F.obj) := by
  let A := ((gradedSymmetricAlgebra P).obj F).obj
  let R := Γ(P,V.val)
  let W := (Scheme.Modules.sectionsFunctor V.val).obj F.obj
  let Z := projectiveLine R
  let q : Z ⟶ Spec R := TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R)
  obtain ⟨e₀,h₀,_⟩ := actual_native_projective_bundle_affine_chart F V.val V.property b
  let e₁ : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R W) ≅ Z :=
    Proj.symmetricAlgebraMapIso R b.equivFun.symm
  have h₁ : e₁.hom ≫ q = TauCeti.SymmetricAlgebra.projToSpec R W :=
    Proj.symmetricAlgebraMapIso_hom_projToSpec R b.equivFun.symm
  let e : Proj (A.gradedSectionsGrading V.val) ≅ Z := e₀ ≪≫ e₁
  have hOver : e.hom ≫ q = Proj.toSpecCoeff (A.gradedSectionsGrading V.val) := by
    change (e₀.hom ≫ e₁.hom) ≫ q = Proj.toSpecCoeff (A.gradedSectionsGrading V.val)
    rw [Category.assoc,h₁]
    exact h₀
  let j₀ : Proj (A.gradedSectionsGrading V.val) ⟶ A.relativeProj :=
    A.relativeProjCover.f ⟨V.val,V.property⟩
  let j : Z ⟶ A.relativeProj := e.inv ≫ j₀
  have H : IsPullback (Proj.toSpecCoeff (A.gradedSectionsGrading V.val)) j₀
      V.property.fromSpec A.relativeProjToBase :=
    A.isPullback_relativeProjCover_fromSpec ⟨V.val,V.property⟩
  refine ⟨j,?_⟩
  change IsPullback q j V.property.fromSpec A.relativeProjToBase
  refine H.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.comp_id] using hOver.symm
  · change j₀ ≫ 𝟙 _ = e.hom ≫ (e.inv ≫ j₀)
    rw [Category.comp_id, Iso.hom_inv_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

end
end BiranII.NativeRankTwoProjectiveBundleCharts
