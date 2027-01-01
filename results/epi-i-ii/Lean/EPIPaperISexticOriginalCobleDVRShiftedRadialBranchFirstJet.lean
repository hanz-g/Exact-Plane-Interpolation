import EPIPaperISexticOriginalCobleDVRShiftedRadialMark
import EPIPaperISexticOriginalCobleDVREulerActualBranchDirectionalJet

/-! Exact first jet of the old reduction of the physical shifted radius.
For each actual branch one of the choices c=0 or c=1 is transverse.
No replacement direction or change to the originally chosen motion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.ActualPlaneChartZero (Poly₂)
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev d (i : Fin 10) (b : Bool) : Fin 2 → K :=
  if b then originalCobleMarkedRightTangent K i else originalCobleMarkedLeftTangent K i
private abbrev Z := originalCobleEulerDVRPlaneBranchDual K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev oldRadius (i : Fin 10) (c : K) := ρ K (originalCobleDVRShiftedRadialPolynomial K v i c)

omit [CharZero K] [IsAlgClosed K] in
private theorem dual_recenter_one_coord (A v₀ : K) :
    let z : TrivSqZeroExt K K := (A,v₀)
    z - (TrivSqZeroExt.inl A : TrivSqZeroExt K K) = TrivSqZeroExt.inr v₀ := by
  let z : TrivSqZeroExt K K := (A,v₀)
  change z - (TrivSqZeroExt.inl A : TrivSqZeroExt K K) = TrivSqZeroExt.inr v₀
  exact TrivSqZeroExt.ext (show A-A=0 from sub_self A) (show v₀-0=v₀ from sub_zero v₀)

theorem originalCobleDVR_shifted_radius_branch_dual_read
    (i : Fin 10) (b : Bool) (c : K) :
    Z K i b (oldRadius K v i c) = TrivSqZeroExt.inr (d K i b 0+c*d K i b 1) := by
  let e := Z K i b
  let A := originalCobleOldRosterA K i
  let B := originalCobleOldRosterB K i
  let u := d K i b 0
  let w := d K i b 1
  have hx : e (MvPolynomial.X (0 : Fin 2)) = (A,u) := MvPolynomial.eval₂Hom_X' _ _ _
  have hy : e (MvPolynomial.X (1 : Fin 2)) = (B,w) := MvPolynomial.eval₂Hom_X' _ _ _
  have hC (a : K) : e (MvPolynomial.C a) = TrivSqZeroExt.inl a :=
    MvPolynomial.eval₂Hom_C _ _ _
  have hA : e (MvPolynomial.X (0 : Fin 2)-MvPolynomial.C A) = TrivSqZeroExt.inr u :=
    (map_sub e _ _).trans ((congrArg₂ (· - ·) hx (hC A)).trans (dual_recenter_one_coord K A u))
  have hB : e (MvPolynomial.X (1 : Fin 2)-MvPolynomial.C B) = TrivSqZeroExt.inr w :=
    (map_sub e _ _).trans ((congrArg₂ (· - ·) hy (hC B)).trans (dual_recenter_one_coord K B w))
  let P : Poly₂ K := MvPolynomial.X 0-MvPolynomial.C A
  let Q : Poly₂ K := MvPolynomial.X 1-MvPolynomial.C B
  have hEq : oldRadius K v i c = P+MvPolynomial.C c*Q :=
    original_coble_DVR_shifted_radius_specializes K v i c
  calc
    _ = e (P+MvPolynomial.C c*Q) := congrArg (fun z : Poly₂ K => e z) hEq
    _ = e P+e (MvPolynomial.C c)*e Q := (map_add e _ _).trans
      (congrArg (fun z => e P+z) (map_mul e _ _))
    _ = TrivSqZeroExt.inr u + TrivSqZeroExt.inr (c*w) :=
      congrArg₂ (· + ·) hA ((congrArg₂ (· * ·) (hC c) hB).trans (TrivSqZeroExt.inl_mul_inr c w))
    _ = _ := (TrivSqZeroExt.inr_add K u (c*w)).symm

theorem originalCobleDVR_shifted_radius_some_actual_firstJet
    (i : Fin 10) (b : Bool) :
    ∃ c : K, (c=0 ∨ c=1) ∧ (Z K i b (oldRadius K v i c)).snd ≠ 0 := by
  let u := d K i b 0
  let w := d K i b 1
  have hRead (c : K) : (Z K i b (oldRadius K v i c)).snd = u+c*w :=
    congrArg (fun z : TrivSqZeroExt K K => z.snd) (originalCobleDVR_shifted_radius_branch_dual_read K v i b c)
  by_cases hu : u=0
  · have hw : w ≠ 0 := by
      intro hw
      apply originalCobleMarkedTangents_det_ne K i
      cases b
      · change originalCobleMarkedLeftTangent K i 0 = 0 at hu
        change originalCobleMarkedLeftTangent K i 1 = 0 at hw
        rw [hu,hw,zero_mul,mul_zero,sub_self]
      · change originalCobleMarkedRightTangent K i 0 = 0 at hu
        change originalCobleMarkedRightTangent K i 1 = 0 at hw
        rw [hu,hw,mul_zero,zero_mul,sub_self]
    refine ⟨1,Or.inr rfl,?_⟩
    rw [hRead, hu,one_mul,zero_add]
    exact hw
  · refine ⟨0,Or.inl rfl,?_⟩
    rw [hRead,zero_mul,add_zero]
    exact hu

end EPIPaperISexticProj.E0AlgebraicSpecialization
