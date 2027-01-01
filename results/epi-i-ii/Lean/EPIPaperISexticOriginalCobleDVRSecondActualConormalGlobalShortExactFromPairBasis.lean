import EPIPaperISexticOriginalCobleDVRSecondActualConormalGlobalPairMapValues
import BiranIINativeBasisShortExact

/-! Thin actual native short-exact criterion; the original typed map values live in their own module. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev t := originalCobleDVRSecondConormalGlobalTauArrow K v
private abbrev p := originalCobleDVRSecondConormalGlobalOldMap K v
private abbrev T := OriginalCobleDVRSecondCentralPairIndex K v
private abbrev W (r : T K v) := originalCobleDVRSecondActualConormalPairChartOpen K v r

private abbrev sτ := originalCobleDVRSecondActualConormalTauPulledSection K v
private abbrev sg := originalCobleDVRSecondActualConormalGPulledSection K v

/-- The actual global native short complex: both maps are the original
included-section maps already built for this specific family. -/
def originalCobleDVRSecondActualConormalShortComplex : ShortComplex (G K).Modules :=
  ShortComplex.mk (t K v) (p K v) (original_Coble_DVR_second_actual_conormal_global_chain_zero K v)

/-- No geometry is changed: iff the actual tau,g section coordinates
are a basis on each genuine first-pair chart, the actual global row
is short exact. The remaining premise will be discharged by the
native conormal chart readback. -/
theorem original_Coble_DVR_second_actual_conormal_short_exact_of_pair_basis
    (hPair : ∀ r : T K v, Function.Bijective
      (fun a : Γ(G K,W K v r) × Γ(G K,W K v r) =>
        a.1 • sτ K v r + a.2 • sg K v r)) :
    (originalCobleDVRSecondActualConormalShortComplex K v).ShortExact := by
  let C := originalCobleDVRSecondActualConormalShortComplex K v
  have hT (r : T K v) (a : Γ(G K,W K v r)) :
      (t K v).app (W K v r) a = a • sτ K v r := by
    have h : a=a • (1 : Γ(G K,W K v r)) := (mul_one a).symm
    exact (congrArg ((t K v).app (W K v r)).hom h).trans
      ((Scheme.Modules.Hom.app_smul (t K v) a _).trans
        (congrArg (a • ·) (original_Coble_DVR_second_actual_conormal_tau_pair_value K v r)))
  have hτ (r : T K v) : (p K v).app (W K v r) (sτ K v r)=0 := by
    have h := congrArg (fun f : C.X₁ ⟶ C.X₃ => f.app (W K v r) (1 : Γ(G K,W K v r))) C.zero
    change (p K v).app (W K v r) ((t K v).app (W K v r) (1 : Γ(G K,W K v r))) = 0 at h
    exact (congrArg ((p K v).app (W K v r)).hom
      (original_Coble_DVR_second_actual_conormal_tau_pair_value K v r).symm).trans h
  have hMap (r : T K v) (a b : Γ(G K,W K v r)) :
      (p K v).app (W K v r) (a • sτ K v r+b • sg K v r) =
        b • (p K v).app (W K v r) (sg K v r) := by
    rw [map_add,Scheme.Modules.Hom.app_smul,Scheme.Modules.Hom.app_smul,hτ,smul_zero,zero_add]
  apply BiranII.NativeBasisShortExact.actual_native_basis_shortExact C (W K v)
    (original_Coble_DVR_second_actual_conormal_pair_basis K v)
  · intro r
    change Function.Injective (fun a : Γ(G K,W K v r) =>
      (t K v).app (W K v r) a)
    let _ : Module Γ(G K,W K v r)
        Γ((Scheme.Modules.pullback (originalCobleDVRSecondCenterInclusion K v)).obj
          (originalCobleDVRSecondCenter K v).sheaf,W K v r) := inferInstance
    intro a b hab
    have hA : a • sτ K v r=b • sτ K v r := (hT r a).symm.trans (hab.trans (hT r b))
    have hB : ((a,0) : Γ(G K,W K v r) × Γ(G K,W K v r))=(b,0) := by
      apply (hPair r).injective
      change a • sτ K v r+(0 : Γ(G K,W K v r)) • sg K v r =
        b • sτ K v r+(0 : Γ(G K,W K v r)) • sg K v r
      simp only [zero_smul,add_zero]
      exact hA
    exact congrArg Prod.fst hB
  · intro r
    change Function.Exact ((t K v).app (W K v r)) ((p K v).app (W K v r))
    intro z
    change (p K v).app (W K v r) z=0 ↔
      ∃ a : Γ(G K,W K v r), (t K v).app (W K v r) a=z
    constructor
    · intro hz
      obtain ⟨⟨a,b⟩,hab⟩ := (hPair r).surjective z
      have h₁ : b • (p K v).app (W K v r) (sg K v r)=0 :=
        (hMap r a b).symm.trans ((congrArg ((p K v).app (W K v r)).hom hab).trans hz)
      have hb : b=0 := (original_Coble_DVR_second_actual_conormal_g_image_basis K v r).injective (h₁.trans (zero_smul _ _).symm)
      have h₀ : a • sτ K v r + b • sg K v r = a • sτ K v r := by
        rw [hb,zero_smul,add_zero]
      exact ⟨a,(hT r a).trans (h₀.symm.trans hab)⟩
    · rintro ⟨a,rfl⟩
      rw [hT,Scheme.Modules.Hom.app_smul,hτ,smul_zero]
  · intro r
    change Function.Surjective ((p K v).app (W K v r))
    intro z
    obtain ⟨b,hb⟩ := (original_Coble_DVR_second_actual_conormal_g_image_basis K v r).surjective z
    exact ⟨b • sg K v r,(Scheme.Modules.Hom.app_smul (p K v) b _).trans hb⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
