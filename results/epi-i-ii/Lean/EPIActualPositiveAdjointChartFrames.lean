import EPIActualNativeAdjointFrames
import EPIPaperISexticOriginalCobleDVRPlaneTwistingCutReadback

/-! Generic chart lemmas: a native adjoint preserves a global unit frame,
and the nonnegative homogeneous power is the genuine Proj chart frame. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualSmallerOpenPullbackFrame
open EPI.ActualPullbackOpenFrame EPI.ActualNativeAdjointFrames
open scoped AlgebraicGeometry

namespace EPI.ActualNativeAdjointFrames
universe u

/-- The comparison is an isomorphism on a true smaller open if it
sends a global section framed on the source chart to one framed there. -/
theorem actual_native_adjoint_isIso_on_framed_smaller_open
    {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (p : M ⟶ (pushforward f).obj N) (s : Γ(M,⊤)) (t : Γ(N,⊤))
    (ht : p.app ⊤ s = t)
    (U : Y.Opens) (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ U)
    (hS : IsIso ((restrictFunctor U.ι).map (M.unitHomEquivTop.symm s)))
    (hT : IsIso ((restrictFunctor V.ι).map (N.unitHomEquivTop.symm t))) :
    IsIso ((restrictFunctor V.ι).map (((pullbackPushforwardAdjunction f).homEquiv M N).symm p)) := by
  let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let L := pullback f
  let R := restrictFunctor V.ι
  let k := ((pullbackPushforwardAdjunction f).homEquiv M N).symm p
  let a := M.unitHomEquivTop.symm s
  let r := N.unitHomEquivTop.symm t
  let b := (pullbackUnitIso f).inv ≫ L.map a
  let C := actualSmallerOpenPullbackComparison f U V hV
  let P := pullback (f.resLE U V hV)
  let u := (restrictFunctor U.ι).map a
  let _ : IsIso u := hS
  have hNat : P.map u ≫ C.hom.app M = C.hom.app O ≫ R.map (L.map a) :=
    C.hom.naturality a
  have he : (C.app O).inv ≫ (P.map u ≫ C.hom.app M) = R.map (L.map a) :=
    (Iso.inv_comp_eq (C.app O)).mpr hNat
  let _ : IsIso (R.map (L.map a)) :=
    he ▸ (inferInstanceAs (IsIso ((C.app O).inv ≫ (P.map u ≫ C.hom.app M))))
  let _ : IsIso (R.map b) := by
    change IsIso (R.map ((pullbackUnitIso f).inv ≫ L.map a))
    rw [Functor.map_comp]
    infer_instance
  have hb : b ≫ k = r := actual_native_adjoint_on_global_unit f p s t ht
  have hbk : R.map b ≫ R.map k = R.map r :=
    ((Functor.map_comp R b k).symm.trans (congrArg R.map hb))
  let _ : IsIso (R.map b ≫ R.map k) := hbk.symm ▸ (show IsIso (R.map r) from hT)
  exact IsIso.of_isIso_comp_left (R.map b) (R.map k)

end EPI.ActualNativeAdjointFrames

namespace AlgebraicGeometry.Proj
universe u
variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {G : ℕ → σ} [GradedRing G]

/-- The global s^n section is the actual thin frame on all opens
inside D(s), with the true O(n) and no base change. -/
theorem actual_positive_chart_global_power_unit_isIso (n : ℕ) (s : A) (hs : s ∈ G 1)
    (U : (Proj G).Opens) (hU : U ≤ basicOpen G s) :
    IsIso ((restrictFunctor U.ι).map ((twistingSheaf G (n : ℤ)).unitHomEquivTop.symm
      (toTwistingSheaf G (rfl : (n : ℤ) = (n : ℤ)) ⊤
        ⟨s^n, by simpa using SetLike.pow_mem_graded n hs⟩))) := by
  let d : G n := ⟨s^n, by simpa using SetLike.pow_mem_graded n hs⟩
  let t := toTwistingSheaf G (rfl : (n : ℤ) = (n : ℤ)) ⊤ d
  apply actual_native_unit_restrict_isIso_of_frame (twistingSheaf G (n : ℤ)) U t
  intro V hV
  let h := hV.trans hU
  have hn : (twistingSheaf G (n : ℤ)).presheaf.map V.leTop.op t =
      twistingSheaf.epiThinChartGenerator n s hs V h :=
    (res_toTwistingSheaf (rfl : (n : ℤ) = (n : ℤ)) V.leTop d).trans
      (epiThinChartGenerator_nat_eq_toTwistingSheaf n s hs V h).symm
  rw [hn]
  exact (twistingSheaf.epiThinChartSectionsLinearEquiv n s hs V h).bijective

end AlgebraicGeometry.Proj
