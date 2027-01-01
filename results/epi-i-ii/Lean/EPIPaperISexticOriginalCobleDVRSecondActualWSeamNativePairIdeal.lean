import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientIdealOnW
import EPIPaperISexticOriginalCobleDVRSecondGlobalWNativePrincipalRange

/-! The actual original Γ seam ideal is regular-principal on every
point of the genuine global W. On a physical g chart its generator
is the true reduction of τ/g, identified with polynomial X over the
actual centre quotient. On a τ chart the original old component is
empty. No chosen global product coordinates or line degrees enter. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII TopologicalSpace
open EPIPaperI.CobleSecondBlowupChart Scheme.IdealSheafData
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev w := originalCobleDVRSecondGlobalWToSecond K v
private abbrev w₀ := originalCobleDVRSecondGlobalWToCentral K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev s := originalCobleDVRSecondCentralGammaToW K v
private abbrev J := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev D := (s K v).ker
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev P := OriginalCobleDVRSecondCentralPairIndex K v
private abbrev B (r : P K v) (t : actualReesIndex (I K v r.U)) :=
  CommRingCat.of (actualReesChart (I K v r.U) t)
private abbrev C (r : P K v) (t : actualReesIndex (I K v r.U)) :=
  CommRingCat.of (nativeExceptionalChartRing (I K v r.U) t)
private abbrev a (r : P K v) (t : actualReesIndex (I K v r.U)) :=
  originalCobleDVRSecondGlobalDegreeOneArrow K v r.U t
private abbrev n (r : P K v) (t : actualReesIndex (I K v r.U)) :=
  originalCobleDVRSecondGlobalWNativeChart K v r.U t
private abbrev q (r : P K v) (t : actualReesIndex (I K v r.U)) : B K v r t ⟶ C K v r t :=
  CommRingCat.ofHom (nativeExceptionalChartQuotient (I K v r.U) t)
private abbrev z (r : P K v) : B K v r r.tg :=
  reesChartRatio (I K v r.U) r.tg r.tτ
private abbrev z₀ (r : P K v) : C K v r r.tg := (q K v r r.tg) (z K v r)
private abbrev specIdeal (R : CommRingCat.{u}) (L : Ideal R) : (Spec R).IdealSheafData :=
  ofIdealTop (L.map (Scheme.ΓSpecIso R).inv.hom)

private theorem seam_comap_native (r : P K v) (t : actualReesIndex (I K v r.U)) :
    (D K v).comap (n K v r t) =
      ((J K v).comap (a K v r t)).comap (Spec.map (q K v r t)) := by
  have h := (original_Coble_DVR_second_global_W_native_principal_cartesian K v r.U t).w
  calc
    _ = ((J K v).comap (w K v)).comap (n K v r t) :=
      congrArg (fun L => L.comap (n K v r t)) (original_coble_actual_old_ambient_ideal_on_global_W K v).symm
    _ = (J K v).comap (n K v r t≫w K v) := (comap_comp _ _ _).symm
    _ = (J K v).comap (Spec.map (q K v r t)≫a K v r t) :=
      congrArg (fun f => (J K v).comap f) h.symm
    _ = _ := comap_comp _ _ _

theorem original_coble_actual_W_seam_ideal_on_g_pair (r : P K v) :
    (D K v).comap (n K v r r.tg) =
      specIdeal (C K v r r.tg) (Ideal.span (Set.singleton (z₀ K v r))) := by
  let φ := q K v r r.tg
  let L : Ideal (B K v r r.tg) := Ideal.span (Set.singleton (z K v r))
  have hL : L.map φ.hom = Ideal.span (Set.singleton (z₀ K v r)) :=
    (Ideal.map_span φ.hom _).trans (congrArg Ideal.span Set.image_singleton)
  exact (seam_comap_native K v r r.tg).trans
    ((congrArg (fun A => A.comap (Spec.map φ)) (original_coble_actual_old_ambient_ideal_on_g_pair K v r)).trans
      ((comap_ofIdealTop_map_ΓSpecIso_inv φ L).trans (congrArg (specIdeal (C K v r r.tg)) hL)))

theorem original_coble_actual_W_seam_ideal_on_tau_pair (r : P K v) :
    (D K v).comap (n K v r r.tτ) = ⊤ :=
  (seam_comap_native K v r r.tτ).trans
    ((congrArg (fun A => A.comap (Spec.map (q K v r r.tτ)))
      (original_coble_actual_old_ambient_ideal_on_tau_pair K v r)).trans (comap_top _))

theorem original_coble_actual_W_seam_native_g_ratio_regular (r : P K v) :
    IsRegular (z₀ K v r) := by
  let A := Γ(F K v,r.U.val)
  let _ : IsDomain A := r.domain
  have hI : I K v r.U = seamPairIdeal r.tg.val r.tτ.val :=
    (show I K v r.U = seamPairIdeal r.tτ.val r.tg.val from r.pair).trans (seamPairIdeal_symm _ _)
  obtain ⟨E,_,hX⟩ := nativeExceptionalChart_polynomial_of_actualPair (I K v r.U)
    r.tg.val r.tτ.val hI r.tg r.tτ rfl rfl r.tau_regular
  have hE : E (z₀ K v r) = (Polynomial.X : (A ⧸ I K v r.U)[X]) := hX
  have hReg : IsRegular (Polynomial.X : (A ⧸ I K v r.U)[X]) := Polynomial.isRegular_X
  apply (Commute.isRegular_iff (fun b : C K v r r.tg => mul_comm (z₀ K v r) b)).mpr
  intro x y h
  apply E.injective
  apply hReg.left
  simpa only [map_mul,hE] using congrArg E h

end EPIPaperISexticProj.E0AlgebraicSpecialization
