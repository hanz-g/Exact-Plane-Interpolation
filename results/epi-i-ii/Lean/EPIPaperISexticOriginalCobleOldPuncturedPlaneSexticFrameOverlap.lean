import EPIPaperISexticOriginalCobleOldPuncturedPlaneSexticFrame
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Pull the actual ambient F/Y_j^6 overlap to the very same affine old
puncture and identify both generators using literal awayι and ΓSpecIso. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev P := (originalCobleOldPuncturedOpen K).toScheme
private abbrev p := originalCobleOldPuncturedLeg K ≫ originalCobleGluedOldProjection K
private abbrev S := Proj (planeGrade K)
private abbrev X (i : Fin 3) := OriginalCoblePlaneChartSpec K i
private abbrev U (i : Fin 3) := Proj.basicOpen (planeGrade K) (planeY K i)
private abbrev k (i : Fin 3) := originalCoblePlaneChartSpecInclusion K i

/- On this chart the old profile uses F/Y_i^6. -/
omit [CharZero K] [IsAlgClosed K] in
private abbrev nativeOldPlaneSexticBase (i : Fin 3) : Γ(S K,U K i) :=
  Proj.awayToSection (planeGrade K) (planeY K i) (originalCoblePlaneChartSextic K i)

omit [CharZero K] [IsAlgClosed K] in
private theorem nativeOldPlaneSexticBase_value (i : Fin 3) (z : U K i) :
    let _ : z.val.asHomogeneousIdeal.toIdeal.IsPrime := z.val.isPrime
    ((nativeOldPlaneSexticBase K i).val z).val =
      Localization.mk (literalSexticImplicitEquation K)
        ((⟨planeY K i,z.property⟩ : z.val.asHomogeneousIdeal.toIdeal.primeCompl)^6) := by
  let _ : z.val.asHomogeneousIdeal.toIdeal.IsPrime := z.val.isPrime
  let F := literalSexticImplicitEquation K
  have h6 : F ∈ planeGrade K 6 :=
    (MvPolynomial.mem_homogeneousSubmodule 6 F).mpr (literalSexticImplicitEquation_homogeneous K)
  have hF : F ∈ planeGrade K (6 • (1 : ℕ)) := by
    simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using h6
  have hread : originalCoblePlaneChartSextic K i =
      Away.mk (planeGrade K) (planeY_grade K i) 6 F hF := rfl
  change ((Proj.awayToSection (planeGrade K) (planeY K i)
    (originalCoblePlaneChartSextic K i)).val z).val = _
  rw [hread]
  exact Proj.val_awayToSection_mk_apply (planeY_grade K i) 6 F hF z

omit [CharZero K] [IsAlgClosed K] in
private abbrev oldCoherent_originalCoblePlaneSexticOnSubopen (i : Fin 3) (V : (S K).Opens) (hi : V ≤ U K i) :
    Γ(S K,V) :=
  (S K).presheaf.map (homOfLE hi).op (nativeOldPlaneSexticBase K i)

omit [CharZero K] [IsAlgClosed K] in
private abbrev oldCoherent_originalCoblePlaneNativeRatioOnSubopen (j i : Fin 3) (V : (S K).Opens) (hj : V ≤ U K j) :
    Γ(S K,V) :=
  (S K).presheaf.map (homOfLE hj).op
    (Proj.awayToSection (planeGrade K) (planeY K j) (literalTargetRatio K j i))

omit [CharZero K] [IsAlgClosed K] in
private theorem originalSexticFraction_compare {R : Type u} [CommRing R] {M : Submonoid R}
    (s t : M) (F : R) :
    Localization.mk F (t^6) =
      (Localization.mk (s : R) t)^6 * Localization.mk F (s^6) := by
  rw [Localization.mk_pow,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change ((t : R)^6*(s : R)^6)*F = (t : R)^6*((s : R)^6*F)
  ring

omit [CharZero K] [IsAlgClosed K] in
private theorem oldCoherent_originalCoblePlaneSexticCoefficient_overlap (i j : Fin 3)
    (V : (S K).Opens) (hi : V ≤ U K i) (hj : V ≤ U K j) :
    oldCoherent_originalCoblePlaneSexticOnSubopen K j V hj =
      (oldCoherent_originalCoblePlaneNativeRatioOnSubopen K j i V hj)^6 *
        oldCoherent_originalCoblePlaneSexticOnSubopen K i V hi := by
  let r := oldCoherent_originalCoblePlaneNativeRatioOnSubopen K j i V hj
  let Fi := oldCoherent_originalCoblePlaneSexticOnSubopen K i V hi
  let Fj := oldCoherent_originalCoblePlaneSexticOnSubopen K j V hj
  change Fj = r^6 * Fi
  apply Proj.ext
  funext x
  apply HomogeneousLocalization.val_injective
  let xi : U K i := ⟨x.val,hi x.property⟩
  let xj : U K j := ⟨x.val,hj x.property⟩
  let _ := x.val.isPrime
  let M := x.val.asHomogeneousIdeal.toIdeal.primeCompl
  let s : M := ⟨planeY K i,xi.property⟩
  let t : M := ⟨planeY K j,xj.property⟩
  let Q := Localization M
  let F := literalSexticImplicitEquation K
  have hv (a : Fin 3) (ha : V ≤ U K a) :
      ((oldCoherent_originalCoblePlaneSexticOnSubopen K a V ha).val x).val =
        (Localization.mk F ((⟨planeY K a,ha x.property⟩ : M)^6) : Q) := by
    let y : U K a := ⟨x.val,ha x.property⟩
    change ((nativeOldPlaneSexticBase K a).val y).val = _
    exact nativeOldPlaneSexticBase_value K a y
  have hvj : (Fj.val x).val = (Localization.mk F (t^6) : Q) := hv j hj
  have hvi : (Fi.val x).val = (Localization.mk F (s^6) : Q) := hv i hi
  have hr : (r.val x).val = (Localization.mk (planeY K i) t : Q) := by
    change ((Proj.awayToSection (planeGrade K) (planeY K j)
      (literalTargetRatio K j i)).val xj).val = _
    simpa only [literalTargetRatio,pow_one] using
      (Proj.val_awayToSection_mk_apply (𝒜 := planeGrade K) (planeY_grade K j) 1
        (planeY K i) (by simpa only [one_nsmul] using planeY_grade K i) xj)
  have hp : ((r^6).val x).val = ((Localization.mk (planeY K i) t : Q)^6) :=
    (congrArg HomogeneousLocalization.val (Proj.pow_apply (planeGrade K) r x 6)).trans
      ((HomogeneousLocalization.val_pow _ _).trans (congrArg (fun z : Q => z^6) hr))
  calc
    (Fj.val x).val = Localization.mk F (t^6) := hvj
    _ = ((Localization.mk (planeY K i) t : Q)^6) * Localization.mk F (s^6) :=
      originalSexticFraction_compare s t F
    _ = ((r^6).val x).val * (Fi.val x).val := congrArg₂ (· * ·) hp.symm hvi.symm
    _ = _ :=
      ((congrArg HomogeneousLocalization.val (Proj.mul_apply (planeGrade K) (r^6) Fi x)).trans
        (HomogeneousLocalization.val_mul _ _)).symm

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleOldPuncturedPlaneSexticFrame_eq_appTop (i : Fin 3)
    {T : Scheme.{u}} [IsAffine T] (l : T ⟶ X K i) [IsOpenImmersion l] :
    originalCobleOldPuncturedPlaneSexticFrame K i l =
      l.appTop (originalCoblePlaneChartSexticGlobal K i) := by
  let A := l ''ᵁ (⊤ : T.Opens)
  let e : (⊤ : T.Opens) ≤ l ⁻¹ᵁ A := (l.preimage_image_eq (⊤ : T.Opens)).ge
  let F := originalCoblePlaneChartSexticGlobal K i
  let ρ := (X K i).presheaf.map (homOfLE (le_top : A ≤ ⊤)).op
  have hTop : l.appLE (⊤ : (X K i).Opens) ⊤ le_top = l.appTop := by
    exact l.appLE_eq_app
  have hcomp : ρ ≫ (l.appIso (⊤ : T.Opens)).hom = l.appTop := by
    calc
      _ = ρ ≫ l.appLE A ⊤ e := congrArg (fun b => ρ ≫ b) (l.appIso_hom' (⊤ : T.Opens))
      _ = l.appLE (⊤ : (X K i).Opens) ⊤ le_top := l.map_appLE e (homOfLE (le_top : A ≤ ⊤)).op
      _ = _ := hTop
  exact ConcreteCategory.congr_hom hcomp F

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleOldPuncturedPlaneSexticFrame_plane_read (i : Fin 3)
    {T : Scheme.{u}} [IsAffine T] (l : T ⟶ X K i) [IsOpenImmersion l]
    (f : T ⟶ S K) (hf : f = l ≫ k K i) (hU : ⊤ ≤ f ⁻¹ᵁ U K i) :
    f.appLE (U K i) ⊤ hU (nativeOldPlaneSexticBase K i) =
      originalCobleOldPuncturedPlaneSexticFrame K i l := by
  subst f
  exact (Proj.comp_awayι_appLE_awayToSection (planeY_grade K i) Nat.zero_lt_one l hU
    (originalCoblePlaneChartSextic K i)).trans
      (originalCobleOldPuncturedPlaneSexticFrame_eq_appTop K i l).symm

theorem originalCobleOldPuncturedPlaneSexticFrame_overlap (i j : Fin 3)
    {T : Scheme.{u}} [IsAffine T]
    (c : T ⟶ P K) (li : T ⟶ X K i) (lj : T ⟶ X K j) [IsOpenImmersion li] [IsOpenImmersion lj]
    (hci : c ≫ p K = li ≫ k K i) (hcj : c ≫ p K = lj ≫ k K j)
    (V : (S K).Opens) (hi : V ≤ U K i) (hj : V ≤ U K j)
    (hV : ⊤ ≤ (c ≫ p K) ⁻¹ᵁ V) :
    let ρ := (c ≫ p K).appLE V ⊤ hV
    let a := ρ (oldCoherent_originalCoblePlaneNativeRatioOnSubopen K j i V hj)
    originalCobleOldPuncturedPlaneSexticFrame K j lj =
      a^6 * originalCobleOldPuncturedPlaneSexticFrame K i li := by
  let f := c ≫ p K
  let ρ : Γ(S K,V) ⟶ Γ(T,⊤) := f.appLE V ⊤ hV
  let b : Γ(S K,V) := oldCoherent_originalCoblePlaneNativeRatioOnSubopen K j i V hj
  let Fi := oldCoherent_originalCoblePlaneSexticOnSubopen K i V hi
  let Fj := oldCoherent_originalCoblePlaneSexticOnSubopen K j V hj
  have hread (a : Fin 3) (l : T ⟶ X K a) [IsOpenImmersion l]
      (hcl : f = l ≫ k K a) (ha : V ≤ U K a) :
      ρ (oldCoherent_originalCoblePlaneSexticOnSubopen K a V ha) =
        originalCobleOldPuncturedPlaneSexticFrame K a l := by
    let Fa : Γ(S K,U K a) := nativeOldPlaneSexticBase K a
    let R := (S K).presheaf.map (homOfLE ha).op
    let e : (⊤ : T.Opens) ≤ f ⁻¹ᵁ U K a := hV.trans (f.preimage_mono ha)
    have h : R ≫ ρ = f.appLE (U K a) ⊤ e := f.map_appLE hV (homOfLE ha).op
    exact (ConcreteCategory.congr_hom h Fa).trans
      (originalCobleOldPuncturedPlaneSexticFrame_plane_read K a l f hcl e)
  have hF : Fj = b^6 * Fi := oldCoherent_originalCoblePlaneSexticCoefficient_overlap K i j V hi hj
  change originalCobleOldPuncturedPlaneSexticFrame K j lj = (ρ b)^6 *
    originalCobleOldPuncturedPlaneSexticFrame K i li
  calc
    _ = ρ Fj := (hread j lj hcj hj).symm
    _ = ρ (b^6 * Fi) := congrArg (fun z : Γ(S K,V) => ρ z) hF
    _ = (ρ b)^6 * ρ Fi := (map_mul ρ.hom _ _).trans
      (congrArg (fun z : Γ(T,⊤) => z * ρ Fi) (map_pow ρ.hom b 6))
    _ = _ := congrArg (fun z : Γ(T,⊤) => (ρ b)^6 * z) (hread i li hci hi)

end EPIPaperISexticProj.E0AlgebraicSpecialization
