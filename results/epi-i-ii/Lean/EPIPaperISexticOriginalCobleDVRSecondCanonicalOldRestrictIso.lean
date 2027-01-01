import EPIPaperISexticOriginalCobleDVRSecondCanonicalOldGChart
import EPIPaperISexticOriginalCobleDVRSecondAmbientCoverByCentralPairs

/-! For each actual old affine pair, the projection from the canonical
old closure restricts to an isomorphism onto that original old affine
open: above the same U every old-closure point lies on the g-chart,
since its actual τ-chart restriction is empty. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII TopologicalSpace
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  (originalCobleDVRSecondAffineOldOpen K v r.U).val
private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev f := originalCobleDVRSecondOldClosureToOriginal K v
private abbrev k := originalCobleDVRSecondOldClosureToCentral K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev l := k K v ≫ c K v

private theorem native_pair_ranges_over_its_affine_base
    (r : OriginalCobleDVRSecondCentralPairIndex K v) (y : Y K v)
    (hy : π K v y ∈ r.U.val) :
    y ∈ Set.range (originalCobleDVRSecondGlobalDegreeOneArrow K v r.U r.tτ) ∪
      Set.range (originalCobleDVRSecondGlobalDegreeOneArrow K v r.U r.tg) := by
  let U := r.U
  let I := J K v U
  let x : U.val.toScheme := ⟨π K v y,hy⟩
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback
    (originalCobleDVRSecondGlobalReesChart_cartesian K v U).flip y x rfl
  let H (t : actualReesIndex I) := Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I t)
  have ht : H r.tτ ⊔ H r.tg = ⊤ :=
    actualRees_pair_opens_cover I r.tτ.val r.tg.val r.pair.symm r.tτ.property.1 r.tg.property.1
  have hz' : z ∈ H r.tτ ⊔ H r.tg := ht.ge (Set.mem_univ z)
  have fromRange (t : actualReesIndex I) (h : z ∈ H t) :
      y ∈ Set.range (originalCobleDVRSecondGlobalDegreeOneArrow K v U t) := by
    have h₀ : z ∈ (ambientNativeChartArrow I t).opensRange :=
      (nativeReesDegreeOneChart_opensRange I t).symm ▸ h
    obtain ⟨u,hu⟩ := Scheme.Hom.mem_opensRange.mp h₀
    refine ⟨u,?_⟩
    change (ambientNativeChartArrow I t ≫ originalCobleDVRSecondGlobalReesChart K v U) u = y
    exact (Scheme.Hom.comp_apply _ _ _).trans
      ((congrArg (fun x => originalCobleDVRSecondGlobalReesChart K v U x) hu).trans hz)
  exact (Opens.mem_sup.mp hz').elim (fun h => Or.inl (fromRange _ h)) (fun h => Or.inr (fromRange _ h))

private theorem closure_does_not_meet_tau_chart
    (r : OriginalCobleDVRSecondCentralPairIndex K v)
    (z : OriginalCobleDVRSecondOldClosure K v) :
    l K v z ∉ Set.range (originalCobleDVRSecondGlobalDegreeOneArrow K v r.U r.tτ) := by
  let a := originalCobleDVRSecondGlobalDegreeOneArrow K v r.U r.tτ
  let x := l K v
  let _ : IsClosedImmersion (c K v) :=
    MorphismProperty.of_isPullback (originalCobleDVRSecondCentralOverOld_cartesian K v).flip
      (originalCobleDVROldToFirst_isClosedImmersion K v)
  let _ : IsClosedImmersion (k K v) := originalCobleDVRSecondOldClosureToCentral_isClosedImmersion K v
  let _ : IsClosedImmersion x := inferInstanceAs (IsClosedImmersion (k K v ≫ c K v))
  have hK : (pullback.fst a x).ker = ⊤ :=
    (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion x a).trans
      (originalCobleDVRSecondOldClosure_on_tau_chart_is_empty K v r.U r.tτ r.tau_eq)
  let T : Scheme.{u} := pullback a x
  let _ : IsEmpty ↥T := (Scheme.Hom.ker_eq_top_iff_isEmpty (pullback.fst a x)).mp hK
  rintro ⟨y,hy⟩
  obtain ⟨s,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := x) y z hy
  exact isEmptyElim (show ↥T from s)

private theorem closure_g_chart_covers_preimage
    (r : OriginalCobleDVRSecondCentralPairIndex K v)
    {z : OriginalCobleDVRSecondOldClosure K v} (hz : f K v z ∈ V K v r) :
    l K v z ∈ Set.range (originalCobleDVRSecondGlobalDegreeOneArrow K v r.U r.tg) := by
  let j := originalCobleDVROldToFirst K v
  let p := originalCobleDVRSecondCentralToOld K v
  have hSquare : l K v ≫ π K v = f K v ≫ j :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun g => k K v ≫ g) (originalCobleDVRSecondCentralOverOld_cartesian K v).w).trans
        (Category.assoc _ _ _).symm)
  have h : π K v (l K v z) = j (f K v z) :=
    (Scheme.Hom.comp_apply _ _ _).symm.trans
      ((congrArg (fun e : OriginalCobleDVRSecondOldClosure K v ⟶ F K v => e z) hSquare).trans
        (Scheme.Hom.comp_apply _ _ _))
  have hx : j (f K v z) ∈ r.U.val := hz
  exact (native_pair_ranges_over_its_affine_base K v r (l K v z) (h.symm ▸ hx)).elim
    (fun hbad => (closure_does_not_meet_tau_chart K v r z hbad).elim) id

theorem originalCobleDVRSecondOldClosureToOriginal_restrict_isIso_on_pair
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    IsIso (morphismRestrict (f K v) (V K v r)) := by
  let U := r.U
  let tg := r.tg
  let tτ := r.tτ
  let O := V K v r
  let a := originalCobleDVRSecondGlobalDegreeOneArrow K v U tg
  have hI₀ : J K v U = seamPairIdeal tτ.val tg.val := r.pair
  have hI : J K v U = seamPairIdeal tg.val tτ.val := hI₀.trans (seamPairIdeal_symm _ _)
  obtain ⟨φ,hs,hk,hc⟩ := originalCobleDVRSecondOldBranchRing_of_actualPair K v U tg tτ
    r.domain r.tau_eq hI r.tau_regular
  obtain ⟨e,he,hPB⟩ := originalCobleDVRSecondOldClosure_g_chart_over_old K v U tg tτ
    r.tau_eq r.g_regular φ hs hk hc
  let t := (originalCobleDVRSecondAffineOldOpen K v U).property.isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom φ)
  have hQ : IsPullback t e a (l K v) := hPB
  let _ : IsOpenImmersion a := @IsOpenImmersion.comp _ _ _
    (ambientNativeChartArrow (J K v U) tg) (originalCobleDVRSecondGlobalReesChart K v U)
    (nativeAmbientChart_isOpenImmersion (J K v U) tg)
    (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U)
  let _ : IsOpenImmersion e := MorphismProperty.of_isPullback hQ (inferInstanceAs (IsOpenImmersion a))
  let D := (f K v) ⁻¹ᵁ O
  have hE : e.opensRange = D := by
    apply Opens.ext
    ext z
    constructor
    · intro hz
      obtain ⟨u,hu⟩ := Scheme.Hom.mem_opensRange.mp hz
      have hfo : f K v (e u) = O.ι u :=
        (Scheme.Hom.comp_apply _ _ _).symm.trans
          (congrArg (fun v : O.toScheme ⟶ OriginalCobleGluedOldArm K => v u) he)
      change f K v z ∈ O
      have hfz : f K v z = O.ι u :=
        (congrArg (f K v) hu).symm.trans hfo
      have hm : O.ι u ∈ O.ι.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨u,rfl⟩
      have huO : O.ι u ∈ O :=
        (congrArg (fun W : (OriginalCobleGluedOldArm K).Opens => O.ι u ∈ W)
          (Scheme.Opens.opensRange_ι O)).mp hm
      exact (congrArg (fun x : OriginalCobleGluedOldArm K => x ∈ O) hfz).mpr huO
    · intro hz
      have hz' : f K v z ∈ O := hz
      obtain ⟨y,hy⟩ := closure_g_chart_covers_preimage K v r hz'
      obtain ⟨u,_,hu⟩ := Scheme.exists_preimage_of_isPullback hQ y z hy
      exact Scheme.Hom.mem_opensRange.mpr ⟨u,hu⟩
  have hRange : Set.range e = Set.range D.ι :=
    congrArg (fun W : (OriginalCobleDVRSecondOldClosure K v).Opens =>
      (W : Set (OriginalCobleDVRSecondOldClosure K v)))
      (hE.trans (Scheme.Opens.opensRange_ι D).symm)
  let d := IsOpenImmersion.isoOfRangeEq e D.ι hRange
  let R := morphismRestrict (f K v) O
  have hfac : d.hom ≫ R = 𝟙 O.toScheme := by
    apply (cancel_mono O.ι).mp
    calc
      (d.hom ≫ R) ≫ O.ι = d.hom ≫ (R ≫ O.ι) := Category.assoc _ _ _
      _ = d.hom ≫ (D.ι ≫ f K v) :=
        congrArg (fun t => d.hom ≫ t) (morphismRestrict_ι (f K v) O)
      _ = (d.hom ≫ D.ι) ≫ f K v := (Category.assoc _ _ _).symm
      _ = e ≫ f K v := congrArg (fun t => t ≫ f K v) (IsOpenImmersion.isoOfRangeEq_hom_fac e D.ι hRange)
      _ = _ := he.trans (Category.id_comp _).symm
  have hR : R = d.inv :=
    (Category.id_comp R).symm.trans
      ((congrArg (fun u => u ≫ R) d.inv_hom_id.symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun u => d.inv ≫ u) hfac).trans (Category.comp_id _))))
  have hIso : IsIso R :=
    (congrArg (fun h : D.toScheme ⟶ O.toScheme => IsIso h) hR).mpr
      (inferInstance : IsIso d.inv)
  exact hIso

end EPIPaperISexticProj.E0AlgebraicSpecialization
