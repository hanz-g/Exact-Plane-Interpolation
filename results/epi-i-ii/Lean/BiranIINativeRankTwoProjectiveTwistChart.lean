import BiranIINativeRankTwoProjectiveBundleCharts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic

/-! The actual rank-two Cartesian chart comparison preserves the
actual tautological twisting class, not just the projection. Use
the same canonical graded symmetric section comparison and basis
map as the original chart. The two explicit degree-one open
covers make the native twisting-sheaf pullback comparison an
isomorphism. -/
namespace BiranII.NativeRankTwoProjectiveTwistChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DirectSum
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry DirectSum
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_rank_two_projective_twist_cartesian_chart
    {P : Scheme.{u}} (F : QuasicoherentSheaf P) (V : P.affineOpens)
    (b : Module.Basis (Fin 2) Γ(P,V.val)
      ((Scheme.Modules.sectionsFunctor V.val).obj F.obj)) :
    ∃ j : projectiveLine Γ(P,V.val) ⟶ projectiveBundle P F.obj,
      IsPullback (TauCeti.SymmetricAlgebra.projToSpec Γ(P,V.val) (Fin 2 → Γ(P,V.val))) j
        V.property.fromSpec (projectiveBundle.projection P F.obj) ∧
      LineBundleClass.pullback j
        (mk (projectiveBundle.twistingSheaf P F.obj 1)) =
      projectiveLine.twistingSheafClass Γ(P,V.val) 1 := by
  let A := ((gradedSymmetricAlgebra P).obj F).obj
  let R := Γ(P,V.val)
  let W := (Scheme.Modules.sectionsFunctor V.val).obj F.obj
  let G := TauCeti.SymmetricAlgebra.homogeneousSubmodule R W
  let Z := projectiveLine R
  let q : Z ⟶ Spec R := TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R)
  let φ := gradedSymmetricAlgebraSectionsGradedHom F V.property
  let ψ := gradedSymmetricAlgebraSectionsGradedHomInv F V.property
  have hφψ : Function.RightInverse ψ φ :=
    (gradedSymmetricAlgebraSectionsEquiv F V.property).apply_symm_apply
  have hψφ : Function.LeftInverse ψ φ :=
    (gradedSymmetricAlgebraSectionsEquiv F V.property).symm_apply_apply
  let e₀ : Proj (A.gradedSectionsGrading V.val) ≅ Proj G :=
    Proj.mapIso φ ψ hφψ hψφ
  have h₀ : e₀.hom ≫ TauCeti.SymmetricAlgebra.projToSpec R W =
      Proj.toSpecCoeff (A.gradedSectionsGrading V.val) :=
    Proj.map_toSpecCoeff G φ _
      (gradedSymmetricAlgebraSectionsGradedHom_algebraMap F V.property)
  let e₁ : Proj G ≅ Z := Proj.symmetricAlgebraMapIso R b.equivFun.symm
  have h₁ : e₁.hom ≫ q = TauCeti.SymmetricAlgebra.projToSpec R W :=
    Proj.symmetricAlgebraMapIso_hom_projToSpec R b.equivFun.symm
  let e : Proj (A.gradedSectionsGrading V.val) ≅ Z := e₀ ≪≫ e₁
  have hOver : e.hom ≫ q = Proj.toSpecCoeff (A.gradedSectionsGrading V.val) := by
    change (e₀.hom ≫ e₁.hom) ≫ q = Proj.toSpecCoeff (A.gradedSectionsGrading V.val)
    rw [Category.assoc,h₁]
    exact h₀
  let C := A.gradedSectionsGrading V.val
  have hCov : ⨆ f : C 1, Proj.basicOpen C (f : ⨁ n, Γ(A.X n,V.val)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top C
      (CommMon.isGeneratedInDegreeOne_iff.mp
        (isGeneratedInDegreeOne_gradedSymmetricAlgebra F) V.val V.property)
  let L₀ : InvertibleSheaf (Proj C) := ⟨Proj.twistingSheaf C 1,
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (fun f : C 1 => (f : ⨁ n, Γ(A.X n,V.val))) (fun f => f.property) hCov 1⟩
  let L₁ : InvertibleSheaf (Proj G) := ⟨Proj.twistingSheaf G 1, inferInstance⟩
  let T : InvertibleSheaf (projectiveBundle P F.obj) := projectiveBundle.twistingSheaf P F.obj 1
  let a : Fin 2 → SymmetricAlgebra R W := fun i => SymmetricAlgebra.ι R W (b i)
  have ha : ∀ i, a i ∈ G 1 := fun i =>
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R W (b i)
  have haCov : ⨆ i, Proj.basicOpen G (a i) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R W b b.span_eq
  let hφ := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφψ.surjective
  let eTw₀ := Proj.pullbackTwistingSheafIso φ hφ a ha haCov 1
  have hTw₀ : LineBundleClass.pullback e₀.hom (mk L₁) = mk L₀ :=
    (pullback_mk e₀.hom L₁).trans (mk_eq_mk_iff.mpr ⟨eTw₀⟩)
  let φ₁ := SymmetricAlgebra.gradedMap R b.equivFun.symm.toLinearMap
  let hφ₁ := HomogeneousIdeal.irrelevant_le_map_of_surjective φ₁
    (SymmetricAlgebra.gradedMap_surjective R b.equivFun.symm.toLinearMap
      b.equivFun.symm.surjective)
  let eTw₁ := Proj.pullbackTwistingSheafIso φ₁ hφ₁ (projectiveLine.coord R)
    (projectiveLine.coord_mem R) (projectiveLine.iSup_basicOpen_coord_eq_top R) 1
  let L₂ : InvertibleSheaf Z :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) 1,
      inferInstance⟩
  have hTw₁ : LineBundleClass.pullback e₁.hom (projectiveLine.twistingSheafClass R 1) =
      mk L₁ := by
    change LineBundleClass.pullback e₁.hom (mk L₂) = mk L₁
    exact (pullback_mk e₁.hom L₂).trans (mk_eq_mk_iff.mpr ⟨eTw₁⟩)
  have hE : LineBundleClass.pullback e.hom (projectiveLine.twistingSheafClass R 1) = mk L₀ :=
    (pullback_comp e₀.hom e₁.hom (projectiveLine.twistingSheafClass R 1)).symm.trans
      ((congrArg (LineBundleClass.pullback e₀.hom) hTw₁).trans hTw₀)
  let j₀ : Proj C ⟶ A.relativeProj := A.relativeProjCover.f ⟨V.val,V.property⟩
  let j : Z ⟶ A.relativeProj := e.inv ≫ j₀
  have hChartTw : LineBundleClass.pullback j₀ (mk T) = mk L₀ :=
    A.pullback_relativeProjCover_f_mk_relativeProjTwistingSheaf
      ⟨V.val,V.property⟩ 1 T.property L₀.property
  have hJ : LineBundleClass.pullback j (mk T) = projectiveLine.twistingSheafClass R 1 := by
    calc
      _ = LineBundleClass.pullback e.inv (LineBundleClass.pullback j₀ (mk T)) :=
        (pullback_comp e.inv j₀ (mk T)).symm
      _ = LineBundleClass.pullback e.inv (mk L₀) :=
        congrArg (LineBundleClass.pullback e.inv) hChartTw
      _ = LineBundleClass.pullback e.inv
          (LineBundleClass.pullback e.hom (projectiveLine.twistingSheafClass R 1)) :=
        congrArg (LineBundleClass.pullback e.inv) hE.symm
      _ = _ := by rw [pullback_comp,e.inv_hom_id,pullback_id]
  have H : IsPullback (Proj.toSpecCoeff C) j₀ V.property.fromSpec A.relativeProjToBase :=
    A.isPullback_relativeProjCover_fromSpec ⟨V.val,V.property⟩
  refine ⟨j,?_,hJ⟩
  change IsPullback q j V.property.fromSpec A.relativeProjToBase
  refine H.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.comp_id] using hOver.symm
  · change j₀ ≫ 𝟙 _ = e.hom ≫ (e.inv ≫ j₀)
    rw [Category.comp_id, Iso.hom_inv_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

end
end BiranII.NativeRankTwoProjectiveTwistChart
