import BiranIISecondGraphNativeAxisNormalized
import BiranIIOriginalTauRatioGraphPowers
import EPIActualNativeReesCoordinateChartSmooth
import EPIActualNativeReesCoordinateChartSmoothMixed
import Mathlib.AlgebraicGeometry.Cover.Open
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The *before-cut* actual marked graph blowup is smooth over its
coefficient base. Its native Proj, actual translated centre and final
ground map are unchanged. This local result does not say that the whole
degeneration including its old/vertical seam is smooth over the parameter. -/
namespace EPI.ActualNativeSecondGraphProjSmooth
open AlgebraicGeometry CategoryTheory HomogeneousLocalization reesAlgebra
open BiranII.OriginalTauRatioGraphPowers BiranII.SecondGraphNativeAxisTensor
open BiranII.SecondGraphNativeAxisNormalized
open EPI.ActualNativeReesCoordinateChartSmooth
open EPI.ActualNativeReesCoordinateChartSmoothMixed
open BiranII.OriginalFirstFixedTensorCoordinateBundle
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_second_graph_proj_smooth_over_coefficient
    {C B : Type u} [CommRing C] [CommRing B]
    (φ : MvPolynomial (Fin 2) C →+* B) (hφ : φ.Etale)
    (q : Fin 2 → C) (J : Ideal B)
    (hJ : J = (RingHom.ker (MvPolynomial.eval q)).map φ) :
    SmoothOfRelativeDimension 2
      (Proj.toSpecCoeff (R := B) (grade J) ≫
        Spec.map (CommRingCat.ofHom
          (φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C)))) := by
  let P := Plane C
  let e : P ≃+* P := ratioOriginToGraph C q
  let F : P →+* B := φ.comp e.toRingHom
  let s (p : Fin 2) : B := F (MvPolynomial.X p)
  have he : e.toRingHom.Etale := RingHom.Etale.of_bijective e.bijective
  have hF : F.Etale := RingHom.Etale.stableUnderComposition _ _ he hφ
  let _ : Algebra P B := F.toAlgebra
  let _ : Module.Flat P B := RingHom.flat_algebraMap_iff.mp
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp hF).1
  have hS (p : Fin 2) : s p = φ (MvPolynomial.X p - MvPolynomial.C (q p)) := by
    change φ (e (MvPolynomial.X p)) = _
    rw [ratio_origin_to_graph_X C q p]
  let x (p : Fin 2) : P := MvPolynomial.X p - MvPolynomial.C (q p)
  have hJspan : J = Ideal.span (Set.range s) := by
    calc
      J = (Ideal.span (Set.range x)).map φ :=
        hJ.trans (congrArg (Ideal.map φ) (ratio_graph_eval_kernel C q))
      _ = Ideal.span (φ '' Set.range x) := Ideal.map_span φ _
      _ = Ideal.span (Set.range s) :=
        congrArg Ideal.span ((Set.range_comp' φ x).symm.trans
          (congrArg Set.range (funext fun p => (hS p).symm)))
  let hx (p : Fin 2) : s p ∈ J := hJspan.symm ▸ Ideal.subset_span ⟨p,rfl⟩
  have hMap : (center C).map (algebraMap P B) = J := by
    change Ideal.map F (Ideal.span ((MvPolynomial.X : Fin 2 → P) '' Set.univ)) = J
    rw [Ideal.map_span, Set.image_image, Set.image_univ]
    exact hJspan.symm
  have hScalar : F.comp (MvPolynomial.C : C →+* P) =
      φ.comp (MvPolynomial.C : C →+* P) := by
    apply RingHom.ext
    intro r
    exact congrArg φ (ratio_origin_to_graph_C C q r)
  let G := grade J
  let b (p : Fin 2) := monomialDegreeOne (hx p)
  let D (p : Fin 2) : Scheme.{u} :=
    Spec (CommRingCat.of (Away G (b p)))
  let l (p : Fin 2) : D p ⟶ Proj G :=
    Proj.awayι G (b p) (monomialDegreeOne_mem_grade (hx p)) (by decide : 0 < (1 : ℕ))
  have hU : (⨆ p : Fin 2, Proj.basicOpen G (b p)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G b (irrelevant_eq_span_monomialDegreeOne hJspan.symm).le
  have hOpen : (⨆ p : Fin 2, (l p).opensRange) = ⊤ :=
    (iSup_congr fun p => Proj.opensRange_awayι G (b p) (monomialDegreeOne_mem_grade (hx p))
      (by decide : 0 < (1 : ℕ))).trans hU
  let cov : (Proj G).OpenCover.{0} := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 2) D l
    (by
      intro y
      have hy : y ∈ (⨆ p : Fin 2, (l p).opensRange) :=
        hOpen.ge (show y ∈ (⊤ : (Proj G).Opens) from trivial)
      obtain ⟨p,hp⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
      obtain ⟨z,hz⟩ := (show y ∈ Set.range (l p) from hp)
      exact ⟨p,z,hz⟩)
    (by
      intro p
      change IsOpenImmersion (Proj.awayι G (b p) (monomialDegreeOne_mem_grade (hx p))
        (by decide : 0 < (1 : ℕ)))
      infer_instance)
  have hRing : HasRingHomProperty (@SmoothOfRelativeDimension.{u} 2)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)) := inferInstance
  have hLocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 2) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 2)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)) hRing
  apply @IsZariskiLocalAtSource.of_openCover (@SmoothOfRelativeDimension.{u} 2)
    hLocal _ _ _ cov
  intro a
  let p : Fin 2 := a
  change SmoothOfRelativeDimension 2
    (Proj.awayι G (b p) (monomialDegreeOne_mem_grade (hx p)) (by decide : 0 < (1 : ℕ)) ≫
      (Proj.toSpecCoeff (R := B) G ≫ Spec.map (CommRingCat.ofHom (φ.comp (MvPolynomial.C : C →+* P)))))
  rw [← Category.assoc, Proj.awayι_toSpecCoeff, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hScalar]
  let d : FixedTensorCoordinateChart F
      (algebraMap B (Away (grade J) (monomialDegreeOne (hx p))))
      (TauCeti.coordinateBlowupSubst (R := C) (Set.univ : Set (Fin 2)) p).toRingHom :=
    secondGraphNativeAxisBundle (K := C) (S := B) J p hMap hx hF
  let fChart := Spec.map (CommRingCat.ofHom
    ((algebraMap B (Away (grade J) (monomialDegreeOne (hx p)))).comp
      (F.comp (MvPolynomial.C : C →+* P))))
  change SmoothOfRelativeDimension 2 fChart
  have hN : SmoothOfRelativeDimension (Nat.card (Fin 2)) fChart :=
    actual_native_rees_coordinate_chart_smooth_over_ground_mixed
      (σ := Fin 2) (k := C) (S := B) F J hx p d
  exact Eq.mp (congrArg (fun n : ℕ => SmoothOfRelativeDimension n fChart)
    (Nat.card_fin 2)) hN

end
end EPI.ActualNativeSecondGraphProjSmooth
