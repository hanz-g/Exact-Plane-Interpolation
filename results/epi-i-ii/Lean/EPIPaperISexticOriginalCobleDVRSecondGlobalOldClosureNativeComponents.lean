import EPIPaperISexticOriginalCobleDVRSecondGlobalOldClosureKernelLocal
import EPIPaperISexticOriginalCobleDVRSecondOriginalOldRatioQuotientBridge

/-! Local descriptions of the canonical original old closure in the
g and τ ambient charts of the same pair. The closure is the actual
old quotient on g and empty on τ. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev B (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) := actualReesChart (J K v U) t
private abbrev V (U : (F K v).affineOpens) := originalCobleDVRSecondAffineOldOpen K v U
private abbrev m (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :=
  originalCobleDVRSecondGlobalDegreeOneTauIdeal K v U t
private abbrev a := originalCobleDVRSecondGlobalDegreeOneArrow K v
private abbrev xι :=
  originalCobleDVRSecondOldClosureToCentral K v ≫ originalCobleDVRSecondCentralToGlobal K v

private abbrev localizeCut {A : Type u} [CommRing A] (M : Ideal A) (z : A) :
    A →+* Localization.Away (Ideal.Quotient.mk M z) :=
  (algebraMap (A ⧸ M) (Localization.Away (Ideal.Quotient.mk M z))).comp (Ideal.Quotient.mk M)

private theorem localizeCut_ker_congr {A : Type u} [CommRing A]
    (M M' : Ideal A) (z : A) (h : M = M') :
    (localizeCut M z).ker = (localizeCut M' z).ker := by cases h; rfl

private theorem nativeClosureKer_readback (U : (F K v).affineOpens)
    (t : actualReesIndex (J K v U)) :
    (xι K v).ker.comap (a K v U t) =
      (Spec.map (CommRingCat.ofHom (localizeCut (m K v U t)
        (algebraMap Γ(F K v,U.val) (B K v U t) t.val)))).ker := by
  let A := Γ(F K v,U.val)
  let B₀ := B K v U t
  let M := m K v U t
  let w := algebraMap A B₀ t.val
  let q : B₀ →+* B₀ ⧸ M := Ideal.Quotient.mk M
  let ℓ : B₀ ⧸ M →+* Localization.Away (q w) := algebraMap _ _
  have h :
      (Spec.map (CommRingCat.ofHom ℓ) ≫ Spec.map (CommRingCat.ofHom q)) =
        Spec.map (CommRingCat.ofHom (ℓ.comp q)) :=
    (Spec.map_comp (CommRingCat.ofHom q) (CommRingCat.ofHom ℓ)).symm.trans
      (congrArg Spec.map (CommRingCat.ofHom_comp q ℓ).symm)
  exact (originalCobleDVRSecondOldClosure_ambient_kernel_on_native_chart K v U t).trans
    (congrArg (fun f : Spec (CommRingCat.of (Localization.Away (q w))) ⟶
      Spec (CommRingCat.of B₀) => f.ker) h)

theorem originalCobleDVRSecondOldClosure_on_g_chart
    (U : (F K v).affineOpens) (tg tτ : actualReesIndex (J K v U))
    (hτ : tτ.val = originalCobleDVRSecondAffineTau K v U)
    (hgτ : ∀ y : Γ(F K v,U.val), tg.val * y ∈ Ideal.span (Set.singleton tτ.val) →
      y ∈ Ideal.span (Set.singleton tτ.val))
    (φ : B K v U tg →+* Γ(OriginalCobleGluedOldArm K,(V K v U).val))
    (hs : Function.Surjective φ)
    (hk : φ.ker = Ideal.span (Set.singleton (reesChartRatio (J K v U) tg tτ)))
    (hc : ∀ y : Γ(F K v,U.val), φ (algebraMap Γ(F K v,U.val) (B K v U tg) y) =
      originalCobleDVRSecondAffineReduction K v U y) :
    (xι K v).ker.comap (a K v U tg) = (Spec.map (CommRingCat.ofHom φ)).ker := by
  let A := Γ(F K v,U.val)
  let B₀ := B K v U tg
  let g := algebraMap A B₀ tg.val
  let M := m K v U tg
  let N := Ideal.span (Set.singleton (algebraMap A B₀ tτ.val))
  have hM : M = N := congrArg (fun y : A => Ideal.span (Set.singleton (algebraMap A B₀ y))) hτ.symm
  let ψ : B₀ →+* Localization.Away (Ideal.Quotient.mk M g) := localizeCut M g
  have hψ : ψ.ker = φ.ker :=
    (localizeCut_ker_congr M N g hM).trans
      (originalCobleDVRSecondOldPunctureKernel_eq_oldAffineQuotientKernel K v U tg tτ hτ hgτ φ hs hk hc)
  let Lift (L : Ideal B₀) : (Spec (CommRingCat.of B₀)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (L.map (Scheme.ΓSpecIso (CommRingCat.of B₀)).inv.hom)
  exact (nativeClosureKer_readback K v U tg).trans
    ((Scheme.Hom.ker_Spec_map (CommRingCat.ofHom ψ)).trans
      ((congrArg Lift hψ).trans (Scheme.Hom.ker_Spec_map (CommRingCat.ofHom φ)).symm))

theorem originalCobleDVRSecondOldClosure_on_tau_chart_is_empty
    (U : (F K v).affineOpens) (tτ : actualReesIndex (J K v U))
    (hτ : tτ.val = originalCobleDVRSecondAffineTau K v U) :
    (xι K v).ker.comap (a K v U tτ) = ⊤ := by
  let A := Γ(F K v,U.val)
  let B₀ := B K v U tτ
  let b := algebraMap A B₀ tτ.val
  let M := m K v U tτ
  let c := originalCobleDVRSecondGlobalDegreeOneCoeff K v U tτ (PowerSeries.X : PowerSeries K)
  have hb : b = c := congrArg (algebraMap A B₀) hτ
  have hcM : c ∈ M := Ideal.mem_span_singleton_self c
  have hbM : b ∈ M := (congrArg (fun z : B₀ => z ∈ M) hb).mpr hcM
  let q : B₀ →+* B₀ ⧸ M := Ideal.Quotient.mk M
  let z := q b
  let L := Localization.Away z
  let u : B₀ ⧸ M →+* L := algebraMap _ _
  have hz : z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hbM
  have hzU : IsUnit (u z) := IsLocalization.Away.algebraMap_isUnit (S := L) z
  have hZ₀ : u z = (0 : L) := (congrArg u hz).trans (map_zero u)
  have hU : IsUnit (0 : L) := (congrArg (fun e : L => IsUnit e) hZ₀).mp hzU
  have h01 : (0 : L) = 1 := isUnit_zero_iff.mp hU
  let r : B₀ →+* L := localizeCut M b
  let _ : IsEmpty (Spec (CommRingCat.of L)) := by
    refine ⟨fun x => ?_⟩
    let p : PrimeSpectrum L := x
    have h : (1 : L) ∈ p.asIdeal := h01 ▸ p.asIdeal.zero_mem
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one p.asIdeal).mpr h)
  exact (nativeClosureKer_readback K v U tτ).trans
    (Scheme.ker_eq_top_of_isEmpty (Spec.map (CommRingCat.ofHom r)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
