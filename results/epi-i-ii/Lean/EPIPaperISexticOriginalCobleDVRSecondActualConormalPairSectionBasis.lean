import EPIPaperISexticOriginalCobleDVRSecondActualLocalConormalSectionTrace
import EPIPaperISexticOriginalCobleDVRSecondActualConormalGlobalShortExactFromPairBasis

/-! On the actual Gamma preimage of every actual regular pair, the two
genuine pulled ideal sections tau,g form a basis. The proof uses the
same closed quotient of the first affine ring and the literal
cotangent readback. Lift the two coefficients through the actual
closed immersion, avoiding any separate tilde scalar-model choice.
This discharges the final original native short-exactness premise. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativePullbackSections BiranII.NativeOpenImmersionUnitSectionBijection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
variable (r : OriginalCobleDVRSecondCentralPairIndex K v)
private abbrev R := Γ(F K v,r.U.val)
private abbrev J := (I K v).ideal r.U
private abbrev Q := CommRingCat.of ((R K v r) ⧸ J K v r)
private abbrev W := originalCobleDVRSecondActualConormalPairChartOpen K v r
private abbrev b := originalCobleDVRSecondCenterAffineChart K v r.U
private abbrev M := (Scheme.Modules.pullback (c K v)).obj (I K v).sheaf
private abbrev ρ : R K v r →+* Γ(G K,W K v r) :=
  ((c K v).app r.U.val).hom
private abbrev t : J K v r := ⟨r.tτ.val,r.tτ.property.1⟩
private abbrev g : J K v r := ⟨r.tg.val,r.tg.property.1⟩
private abbrev s := originalCobleDVRSecondActualConormalPairSection K v r
private abbrev zτ := originalCobleDVRSecondActualConormalTauPulledSection K v r
private abbrev zg := originalCobleDVRSecondActualConormalGPulledSection K v r
private abbrev e := originalCobleDVRSecondActualConormalPairFrame K v r
private abbrev l := original_Coble_DVR_second_actual_conormal_chart_top_le K v r
private abbrev C := ModuleCat.of (Q K v r) (J K v r).Cotangent

private theorem centre_surjective : Function.Surjective (ρ K v r) := by
  let _ : IsClosedImmersion (c K v) := originalCobleDVRSecondCenter_isClosedImmersion K v
  exact (c K v).app_surjective r.U.val r.U.property

private theorem centre_ker : J K v r = RingHom.ker (ρ K v r) := by
  let _ : IsClosedImmersion (c K v) := originalCobleDVRSecondCenter_isClosedImmersion K v
  exact Scheme.Hom.ker_apply (c K v) r.U

private def readCotangentSection (z : Γ(M K v,W K v r)) :
    Γ(tilde (C K v r), (⊤ : (Spec (Q K v r)).Opens)) :=
  (originalCobleDVRSecondActualLocalConormalTildeIso K v r.U).hom.app ⊤
    (actualNativePullSectionLE (b K v r) (M K v) (W K v r) ⊤ (l K v r) z)

private theorem readCotangentSection_bijective :
    Function.Bijective (readCotangentSection K v r) := by
  let _ : IsOpenImmersion (b K v r) := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v r.U
  have hW : (b K v r).opensRange=W K v r :=
    TopologicalSpace.Opens.ext (originalCobleDVRSecondCenterAffineChart_range K v r.U)
  have hPre : (b K v r) ⁻¹ᵁ W K v r=⊤ :=
    (congrArg (fun U : (G K).Opens => (b K v r) ⁻¹ᵁ U) hW.symm).trans
      ((b K v r).preimage_opensRange)
  let d : (⊤ : (Spec (Q K v r)).Opens) ⟶ (b K v r) ⁻¹ᵁ W K v r := homOfLE (l K v r)
  have hd : d=eqToHom hPre.symm := Subsingleton.elim _ _
  let _ : IsIso d := by rw [hd]; infer_instance
  have hPull : Function.Bijective (actualNativePullSection (b K v r) (M K v) (W K v r)) :=
    actual_native_openImmersion_unit_section_bijective (b K v r) (W K v r) hW.symm.le (M K v)
  let P := (Scheme.Modules.pullback (b K v r)).obj (M K v)
  have hRes : Function.Bijective (P.presheaf.map d.op) := ConcreteCategory.bijective_of_isIso _
  have hIso : Function.Bijective
      ((originalCobleDVRSecondActualLocalConormalTildeIso K v r.U).hom.app ⊤) :=
    ConcreteCategory.bijective_of_isIso _
  exact hIso.comp (hRes.comp hPull)

private theorem original_pair_section_linear (a d : R K v r) :
    s K v r (a • t K v r+d • g K v r) =
      a • s K v r (t K v r)+d • s K v r (g K v r) := by
  let inc : Γ((I K v).sheaf,r.U.val) → R K v r := (I K v).sheafι.app r.U.val
  apply (I K v).sheafι_app_injective r.U.val
  change inc (s K v r (a • t K v r+d • g K v r)) =
    inc (a • s K v r (t K v r)+d • s K v r (g K v r))
  have hL : inc (s K v r (a • t K v r+d • g K v r)) =
      a*(t K v r).val+d*(g K v r).val :=
    (I K v).sheafι_app_sectionMk _ _
  have ht : inc (s K v r (t K v r))=(t K v r).val :=
    (I K v).sheafι_app_sectionMk _ _
  have hg : inc (s K v r (g K v r))=(g K v r).val :=
    (I K v).sheafι_app_sectionMk _ _
  have h₁ : inc (a • s K v r (t K v r)) = a*inc (s K v r (t K v r)) :=
    Scheme.Modules.Hom.app_smul (I K v).sheafι a (s K v r (t K v r))
  have h₂ : inc (d • s K v r (g K v r)) = d*inc (s K v r (g K v r)) :=
    Scheme.Modules.Hom.app_smul (I K v).sheafι d (s K v r (g K v r))
  have hA : inc (a • s K v r (t K v r)+d • s K v r (g K v r)) =
      inc (a • s K v r (t K v r)) + inc (d • s K v r (g K v r)) :=
    map_add ((I K v).sheafι.app r.U.val).hom _ _
  have hR : inc (a • s K v r (t K v r)+d • s K v r (g K v r)) =
      a*(t K v r).val+d*(g K v r).val :=
    hA.trans ((congrArg₂ (·+·) h₁ h₂).trans
      (congrArg₂ (·+·) (congrArg (a*·) ht) (congrArg (d*·) hg)))
  exact hL.trans hR.symm

private theorem actual_pair_read (a d : R K v r) :
    readCotangentSection K v r
      (ρ K v r a • zτ K v r+ρ K v r d • zg K v r) =
      tilde.toOpen (C K v r) ⊤
        (e K v r (Ideal.Quotient.mk (J K v r) a,Ideal.Quotient.mk (J K v r) d)) := by
  let _ : Module Γ(G K,W K v r) Γ(M K v,W K v r) := inferInstance
  let pull : Γ((I K v).sheaf,r.U.val) → Γ(M K v,W K v r) :=
    actualNativePullSection (c K v) (I K v).sheaf r.U.val
  have h₁ : pull (s K v r (a • t K v r+d • g K v r)) =
      pull (a • s K v r (t K v r)+d • s K v r (g K v r)) :=
    congrArg pull (original_pair_section_linear K v r a d)
  have h₂ : pull (a • s K v r (t K v r)+d • s K v r (g K v r)) =
      pull (a • s K v r (t K v r))+pull (d • s K v r (g K v r)) :=
    map_add (((pullbackPushforwardAdjunction (c K v)).unit.app (I K v).sheaf).app r.U.val).hom _ _
  have hτ : pull (a • s K v r (t K v r)) = ρ K v r a • zτ K v r :=
    actualNativePullSection_mul (c K v) (I K v).sheaf r.U.val a (s K v r (t K v r))
  have hg : pull (d • s K v r (g K v r)) = ρ K v r d • zg K v r :=
    actualNativePullSection_mul (c K v) (I K v).sheaf r.U.val d (s K v r (g K v r))
  have hAdd : pull (s K v r (a • t K v r+d • g K v r)) =
      ρ K v r a • zτ K v r+ρ K v r d • zg K v r :=
    h₁.trans (h₂.trans (congrArg₂ (·+·) hτ hg))
  have hRead := original_Coble_DVR_second_actual_local_conormal_section_read K v r
    (a • t K v r+d • g K v r)
  change readCotangentSection K v r (pull (s K v r (a • t K v r+d • g K v r))) = _ at hRead
  exact (congrArg (readCotangentSection K v r) hAdd.symm).trans
    (hRead.trans (congrArg (tilde.toOpen (C K v r) ⊤)
      (original_Coble_DVR_second_actual_conormal_pair_frame_read K v r a d).symm))

/-- Actual native basis on the original Gamma pair chart. -/
theorem original_Coble_DVR_second_actual_conormal_pair_section_basis :
    Function.Bijective (fun x : Γ(G K,W K v r) × Γ(G K,W K v r) =>
      x.1 • zτ K v r+x.2 • zg K v r) := by
  let B := readCotangentSection K v r
  let φ := fun x : Γ(G K,W K v r) × Γ(G K,W K v r) => x.1 • zτ K v r+x.2 • zg K v r
  have hB := readCotangentSection_bijective K v r
  let _ : IsIso (tilde.toOpen (C K v r) ⊤) :=
    tilde.isIso_toOpen_top (R := Q K v r) (M := C K v r)
  have hTilde : Function.Bijective (tilde.toOpen (C K v r) ⊤) :=
    ConcreteCategory.bijective_of_isIso _
  let α : Q K v r →+* Γ(G K,W K v r) :=
    Ideal.Quotient.lift (J K v r) (ρ K v r) (fun x hx =>
      RingHom.mem_ker.mp (centre_ker K v r ▸ hx))
  constructor
  · rintro ⟨a,b⟩ ⟨a',b'⟩ he
    obtain ⟨x,rfl⟩ := centre_surjective K v r a
    obtain ⟨y,rfl⟩ := centre_surjective K v r b
    obtain ⟨x',rfl⟩ := centre_surjective K v r a'
    obtain ⟨y',rfl⟩ := centre_surjective K v r b'
    have h : (Ideal.Quotient.mk (J K v r) x,Ideal.Quotient.mk (J K v r) y) =
        (Ideal.Quotient.mk (J K v r) x',Ideal.Quotient.mk (J K v r) y') :=
      (e K v r).injective (hTilde.injective ((actual_pair_read K v r x y).symm.trans
        ((congrArg B he).trans (actual_pair_read K v r x' y'))))
    exact Prod.ext (congrArg (fun z => α z.1) h) (congrArg (fun z => α z.2) h)
  · intro z
    obtain ⟨w,hw⟩ := hTilde.surjective (B z)
    obtain ⟨⟨a,d⟩,had⟩ := (e K v r).surjective w
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective d
    refine ⟨(ρ K v r x,ρ K v r y), hB.injective ?_⟩
    change B (φ (ρ K v r x,ρ K v r y))=B z
    exact (actual_pair_read K v r x y).trans ((congrArg (tilde.toOpen (C K v r) ⊤) had).trans hw)

/-- Original Lemma 2.4: global actual conormal short exactness,
on the same original Gamma, first-family centre, and tau class.
No assertion here of a balanced global splitting. -/
theorem original_Coble_DVR_second_actual_conormal_global_short_exact :
    (originalCobleDVRSecondActualConormalShortComplex K v).ShortExact :=
  original_Coble_DVR_second_actual_conormal_short_exact_of_pair_basis K v
    (original_Coble_DVR_second_actual_conormal_pair_section_basis K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
