import BiranIIOriginalPlaneNativeTripleSum
import BiranIINativeThreeOpenHigherVanishing
import BiranIINativeNoetherianAffineTildeAcyclic
import BiranIINativeOpenImmersionCohomologyVanishing
import BiranIIOriginalTauFirstPositiveTwisting
import BiranIINativeSchemeIsoPullbackCohomology
import EPIThinProjTwistLocalFrame
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Actual original projective plane higher cohomology, not a Čech
surrogate. The seven standard chart intersections are genuinely framed
Noetherian affine opens and the literal triple sum holds in D ≥ -2.
The same original Option(Fin2) labelled P² is transported by its actual
positive twisting rename (including n = 0). -/
namespace EPIShared.NativeOriginalSignedPlaneHigherZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open EPIPaperI.CriticalOriginalProjectiveProductFractionCharts
open BiranII.OriginalPlaneActualCechPrimitive BiranII.OriginalPlaneNativeTripleSum
open BiranII.NativeThreeOpenHigherVanishing
open BiranII.NativeNoetherianAffineTildeAcyclic BiranII.NativeOpenImmersionCohomologyVanishing
open BiranII.OriginalTauFirstPlaneLabels BiranII.OriginalTauFirstPositiveTwisting
open BiranII.NativeSchemeIsoPullbackCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem plane_framed_affine_open_zero (k : Type u) [Field k] (D : ℤ)
    (i : Fin 3) (V : (Proj (planeGrading k)).Opens) (hV : V ≤ S k i)
    (hAff : IsAffineOpen V) (q : ℕ) :
    Subsingleton (cohomologyOn (O k D) (q+1) V) := by
  let X := Proj (planeGrading k)
  let M := O k D
  let _ : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecCoeff (R := k) (planeGrading k))
  have hXi : (MvPolynomial.X i : MvPolynomial (Fin 3) k) ∈ planeGrading k 1 :=
    MvPolynomial.X_mem_homogeneousSubmodule i
  have hV' : V ≤ Proj.basicOpen (planeGrading k) (MvPolynomial.X i) := hV
  have e : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι := by
    refine EPI.ActualOpenModuleFrame.frameIso M V
      (Proj.twistingSheaf.epiThinChartGenerator D (MvPolynomial.X i) hXi V hV') ?_
    intro U hUV
    have hU' : U ≤ Proj.basicOpen (planeGrading k) (MvPolynomial.X i) := hUV.trans hV'
    have hg : M.presheaf.map (homOfLE hUV).op
        (Proj.twistingSheaf.epiThinChartGenerator D (MvPolynomial.X i) hXi V hV') =
        Proj.twistingSheaf.epiThinChartGenerator D (MvPolynomial.X i) hXi U hU' :=
      Proj.twistingSheaf.res_epiThinChartGenerator D (MvPolynomial.X i) hXi V hV' (homOfLE hUV)
    exact Eq.mpr (congrArg (fun s : Γ(M,U) =>
      Function.Bijective (fun r : Γ(X,U) => r • s)) hg)
      (Proj.twistingSheaf.epiThinChartSectionsLinearEquiv D (MvPolynomial.X i) hXi U hU').bijective
  let _ : IsNoetherianRing Γ(X,V) :=
    IsLocallyNoetherian.component_noetherian ⟨V,hAff⟩
  let f : Spec Γ(X,V) ⟶ V.toScheme := hAff.isoSpec.inv
  let j : Spec Γ(X,V) ⟶ X := hAff.fromSpec
  let _ : IsOpenImmersion f := inferInstance
  let _ : IsOpenImmersion j := hAff.isOpenImmersion_fromSpec
  let eJ : M.restrict j ≅ SheafOfModules.unit (Spec Γ(X,V)).ringCatSheaf :=
    (Scheme.Modules.restrictFunctorComp f V.ι).app M ≪≫
      (Scheme.Modules.restrictFunctor f).mapIso e.symm ≪≫ Scheme.Modules.restrictUnitIso f
  have hZ := actual_native_noetherian_spec_unit_succ_zero (R := Γ(X,V)) q
  have hJ : Subsingleton (Cohomology (M.restrict j) (q+1)) :=
    (Scheme.Modules.subsingleton_cohomology_congr eJ (q+1)).mpr hZ
  have hRange : j.opensRange = V := hAff.opensRange_fromSpec
  have hh := actual_native_open_immersion_cohomology_succ_zero_iff j M q
  rw [hRange] at hh
  exact hh.mpr hJ

private theorem native_res_comp {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (i : U ⟶ V) (j : V ⟶ W) (t : Γ(M,W)) :
    M.presheaf.map i.op (M.presheaf.map j.op t) = M.presheaf.map (i ≫ j).op t :=
  (ConcreteCategory.congr_hom (M.presheaf.map_comp j.op i.op) t).symm

theorem actual_original_signed_plane_higher_zero (k : Type u) [Field k] (D : ℤ)
    (hD : -2 ≤ D) (q : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf (planeGrading k) D) (q+2)) := by
  let X := Proj (planeGrading k)
  let M := O k D
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let U : Fin 3 → X.Opens := S k
  let V := (U 0 ⊓ U 1) ⊓ U 2
  have hP (i j : Fin 3) : P k i j = U i ⊓ U j := original_pair_open k i j
  have hT : T k = V := original_triple_open k 0 1 2
  have hAffU (i : Fin 3) : IsAffineOpen (U i) :=
    Proj.isAffineOpen_basicOpen (planeGrading k) _
      (MvPolynomial.X_mem_homogeneousSubmodule i) Nat.one_pos
  have hAffP (i j : Fin 3) : IsAffineOpen (U i ⊓ U j) := by
    rw [← hP i j]
    exact Proj.isAffineOpen_basicOpen (planeGrading k) (pairDenominator k i j).val
      (pairDenominator k i j).mem (pairDenominator k i j).positive
  have hAffV : IsAffineOpen V := by
    rw [← hT]
    exact Proj.isAffineOpen_basicOpen (planeGrading k) (tripleDenominator k 0 1 2).val
      (tripleDenominator k 0 1 2).mem (tripleDenominator k 0 1 2).positive
  have hU (i : Fin 3) (n : ℕ) : Subsingleton (F.H' (n+1) (U i)) :=
    plane_framed_affine_open_zero k D i (U i) le_rfl (hAffU i) n
  have hPair (i j : Fin 3) (n : ℕ) : Subsingleton (F.H' (n+1) (U i ⊓ U j)) :=
    plane_framed_affine_open_zero k D i (U i ⊓ U j) inf_le_left (hAffP i j) n
  have hTriple (n : ℕ) : Subsingleton (F.H' (n+1) V) :=
    plane_framed_affine_open_zero k D 0 V (inf_le_left.trans inf_le_left) hAffV n
  have hSplit (s : F.obj.obj (op V)) :
      ∃ (a : F.obj.obj (op (U 0 ⊓ U 1))) (b : F.obj.obj (op (U 0 ⊓ U 2)))
        (c : F.obj.obj (op (U 1 ⊓ U 2))),
        F.obj.map (homOfLE (inf_le_left : V ≤ U 0 ⊓ U 1)).op a +
          F.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
            V ≤ U 0 ⊓ U 2)).op b +
          F.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
            V ≤ U 1 ⊓ U 2)).op c = s := by
    let j : T k ⟶ V := homOfLE hT.le
    let _ : IsIso j := homOfLE_isIso_of_eq _ hT
    let r₀₁ : U 0 ⊓ U 1 ⟶ P k 0 1 := homOfLE (hP 0 1).ge
    let r₀₂ : U 0 ⊓ U 2 ⟶ P k 0 2 := homOfLE (hP 0 2).ge
    let r₁₂ : U 1 ⊓ U 2 ⟶ P k 1 2 := homOfLE (hP 1 2).ge
    let l₀₁ : V ⟶ U 0 ⊓ U 1 := homOfLE inf_le_left
    let l₀₂ : V ⟶ U 0 ⊓ U 2 := homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    let l₁₂ : V ⟶ U 1 ⊓ U 2 := homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    change Γ(M,V) at s
    obtain ⟨a,b,c,h⟩ :=
      actual_original_plane_O_triple_sum k D hD (M.presheaf.map j.op s)
    refine ⟨M.presheaf.map r₀₁.op a,M.presheaf.map r₀₂.op b,M.presheaf.map r₁₂.op c,?_⟩
    change M.presheaf.map l₀₁.op (M.presheaf.map r₀₁.op a) +
      M.presheaf.map l₀₂.op (M.presheaf.map r₀₂.op b) +
      M.presheaf.map l₁₂.op (M.presheaf.map r₁₂.op c) = s
    apply (ConcreteCategory.bijective_of_isIso (M.presheaf.map j.op)).injective
    rw [map_add,map_add,native_res_comp M j l₀₁,native_res_comp M (j ≫ l₀₁) r₀₁,
      native_res_comp M j l₀₂,native_res_comp M (j ≫ l₀₂) r₀₂,
      native_res_comp M j l₁₂,native_res_comp M (j ≫ l₁₂) r₁₂]
    have h₀₁ : (j ≫ l₀₁) ≫ r₀₁ = homOfLE (actual_triple_open_pair k 0 1) := Subsingleton.elim _ _
    have h₀₂ : (j ≫ l₀₂) ≫ r₀₂ = homOfLE (actual_triple_open_pair k 0 2) := Subsingleton.elim _ _
    have h₁₂ : (j ≫ l₁₂) ≫ r₁₂ = homOfLE (actual_triple_open_pair k 1 2) := Subsingleton.elim _ _
    rw [h₀₁,h₀₂,h₁₂]
    exact h
  have hCov : (⨆ i : Fin 3, U i) = ⊤ := by
    change (⨆ i : Fin 3, Proj.basicOpen (planeGrading k) (MvPolynomial.X i)) = ⊤
    exact Proj.iSup_basicOpen_eq_top (planeGrading k) MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  have hTop : (U 0 ⊔ U 1) ⊔ U 2 = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∈ ⨆ i : Fin 3, U i := hCov.symm ▸ Opens.mem_top x
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    fin_cases i
    · exact Opens.mem_sup.mpr (Or.inl (Opens.mem_sup.mpr (Or.inl hi)))
    · exact Opens.mem_sup.mpr (Or.inl (Opens.mem_sup.mpr (Or.inr hi)))
    · exact Opens.mem_sup.mpr (Or.inr hi)
  have hZ := actual_native_three_open_higher_zero_of_triple_sum F (U 0) (U 1) (U 2)
    (hU 0) (hU 1) (hU 2) (hPair 0 1) (hPair 0 2) (hPair 1 2) hTriple hSplit q
  rw [hTop] at hZ
  change Subsingleton (F.H.{u} (q+2))
  exact (F.subsingleton_H_iff_subsingleton_H' (q+2) isTerminalTop).mpr hZ

theorem actual_original_option_plane_positive_higher_zero (k : Type u) [Field k] (n q : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (n : ℤ)) (q+2)) := by
  let G := MvPolynomial.homogeneousSubmodule (Fin 3) k
  let H := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let e := tauFirstPlaneIso k
  let _ : (Proj G).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) G⟩
  let _ : (Proj H).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) H⟩
  let _ : e.hom.IsOver (Spec (CommRingCat.of k)) := ⟨tau_first_plane_iso_over_ground k⟩
  obtain ⟨eT,_hT⟩ := actual_original_tau_first_positive_twisting_rename k n
  let E := nativeSchemeIsoPullbackCohomologyEquiv k e
    (Proj.twistingSheaf G (n:ℤ)) (Proj.twistingSheaf H (n:ℤ)) eT.symm (q+2)
  have h := actual_original_signed_plane_higher_zero k (n:ℤ) (by omega) q
  exact ⟨fun x y => E.injective (h.elim (E x) (E y))⟩

end
end EPIShared.NativeOriginalSignedPlaneHigherZero
