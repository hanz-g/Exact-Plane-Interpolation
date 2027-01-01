import EPIPaperISexticOriginalCobleWActualEulerNativeRowChoice
import EPIPaperISexticOriginalCobleDVRSecondWLocalNativeEulerRowGlobalPoint
import EPIPaperISexticOriginalCobleDVRSecondEulerGammaOpenCover
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerLocalCompatibility
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalEulerLocalCompatibility
import EPIPaperISexticOriginalCobleDVRActualGammaAWholeEulerAgreement

/-! Every actual W point in the given Euler axis lies in a genuine
native row chart with the correct original A/Q or off-A T ancestry,
as soon as the global p_z has the literal same local factorization.
Use the actual original Γ open cover and native Cartesian point lift. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev AChart := originalCobleGammaConormalAChart K
attribute [local instance] originalCobleGammaConormalAChart_isOpenImmersion
private abbrev δA (A : D K) := originalCobleDVRActualGammaAFiniteEulerDelta K A
private abbrev PA (A : D K) (r : Q K A) :=
  originalCobleDVRSecondW_axisEulerProjection K (v K) (U K A) r.t r.s r.R 1 0 (δA K A) false
private abbrev j (B : (originalCobleDVRFirstGlued K (v K)).affineOpens) :=
  originalCobleDVRSecondCenterAffineChart K (v K) B
private abbrev V (R : OriginalCobleWNativeChosenRow K (v K)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) R.affine R.index).val
private abbrev Z (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)

private abbrev Qr (A : D K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
private abbrev PR (A : D K) (r : Q K A) (s : Qr K A r) :=
  originalCobleDVRSecondW_axisEulerProjection K (v K) (U K A) r.t s.s s.R 1 0
    (originalCobleDVRActualGammaAReciprocalEulerDelta K A) true
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1

private theorem gammaA_row_nonempty (A : D K) (r : Q K A) (i : Fin 2) :
    Nonempty (OriginalCobleWActualGammaARow K A r i) := by
  obtain ⟨h₀,h₁⟩ := original_Coble_DVR_GammaA_actual_finite_normalized_native_rows K A r
  fin_cases i
  · exact h₀
  · exact h₁

private theorem offA_row_nonempty (b : Bool) (S : T K b) (i : Fin 2)
    [Nontrivial (OriginalCobleDVRSecondCentreAffineRing K (v K) S.r.U)] :
    Nonempty (OriginalCobleWActualOffARow K b S i) := by
  cases b
  · obtain ⟨h₀,h₁⟩ := original_Coble_W_actual_offA_finite_axis_normalized_native_rows K (v K) S
    fin_cases i
    · exact h₀
    · exact h₁
  · obtain ⟨h₀,h₁⟩ := original_Coble_W_actual_offA_reciprocal_axis_normalized_native_rows K (v K) S
    fin_cases i
    · exact h₀
    · exact h₁

private theorem gammaA_reciprocal_row_nonempty (A : D K) (r : Q K A) (s : Qr K A r) (i : Fin 2) :
    Nonempty (OriginalCobleWActualGammaAReciprocalRow K A r s i) := by
  obtain ⟨h₀,h₁⟩ := original_Coble_DVR_GammaA_actual_reciprocal_normalized_native_rows K A r s
  fin_cases i
  · exact h₀
  · exact h₁

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_GammaA_native_row_contains_axis_point
    (A : D K) (r : Q K A) (s : Qr K A r) (p_z : W K ⟶ Proj (grade K))
    (hA : pullback.snd (AChart K) (q K)≫p_z=originalCobleDVRActualGammaAFiniteEulerProjection K A r)
    (i : Fin 2) (x : W K) (hx : p_z x∈Z K i) (hBase : q K x∈Set.range (AChart K)) :
    ∃ S : OriginalCobleWActualEulerNativeRowChoice K A r s 1 i,
      f K x∈V K (originalCobleWActualEulerNativeChosenRow K S) := by
  obtain ⟨y,hy⟩ := hBase
  have hb : j K (U K A) (r.e.hom y)=q K x :=
    (Scheme.Hom.comp_apply r.e.hom (j K (U K A)) y).symm.trans
      ((congrArg (fun z => z y) r.he).trans hy)
  have hp : pullback.snd (j K (U K A)) (q K)≫p_z=PA K A r :=
    (original_Coble_DVR_actual_GammaA_local_Euler_compatibility K A r p_z hA).trans
      (original_Coble_DVR_GammaA_finite_axis_normalizer_is_actual_local K A r).symm
  obtain ⟨S⟩ := gammaA_row_nonempty K A r i
  exact ⟨.gammaA rfl S,original_Coble_W_actual_local_native_Euler_row_contains_global_point K (v K)
    (U K A) r.t r.s (PA K A r) p_z hp i _ _ S x hx ⟨r.e.hom y,hb⟩⟩

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_GammaA_reciprocal_native_row_contains_axis_point
    (A : D K) (r : Q K A) (s : Qr K A r) (p_z : W K ⟶ Proj (grade K))
    (hA : pullback.snd (AChart K) (q K)≫p_z=originalCobleDVRActualGammaAFiniteEulerProjection K A r)
    (i : Fin 2) (x : W K) (hx : p_z x∈Z K i) (hBase : q K x∈Set.range (AChart K)) :
    ∃ S : OriginalCobleWActualEulerNativeRowChoice K A r s 0 i,
      f K x∈V K (originalCobleWActualEulerNativeChosenRow K S) := by
  obtain ⟨y,hy⟩ := hBase
  have hb : j K (U K A) (r.e.hom y)=q K x :=
    (Scheme.Hom.comp_apply r.e.hom (j K (U K A)) y).symm.trans
      ((congrArg (fun z => z y) r.he).trans hy)
  have hRec := hA.trans (originalCobleDVRActualGammaA_whole_finite_reciprocal_Euler_agree K A r s)
  have hp : pullback.snd (j K (U K A)) (q K)≫p_z=PR K A r s :=
    (original_Coble_DVR_actual_GammaA_local_reciprocal_Euler_compatibility K A r s p_z hRec).trans
      (original_Coble_W_reciprocal_axis_projection_is_local_one_zero K (v K) (U K A) r.t s.s s.R
        (originalCobleDVRActualGammaAReciprocalEulerDelta K A)).symm
  obtain ⟨S⟩ := gammaA_reciprocal_row_nonempty K A r s i
  exact ⟨.gammaAReciprocal rfl S,original_Coble_W_actual_local_native_Euler_row_contains_global_point K (v K)
    (U K A) r.t s.s (PR K A r s) p_z hp i _ _ S x hx ⟨r.e.hom y,hb⟩⟩

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_offA_native_row_contains_axis_point
    (A : D K) (r : Q K A) (s : Qr K A r) (p_z : W K ⟶ Proj (grade K))
    (b : Bool) (T₀ : T K b)
    (hP : pullback.snd (j K T₀.r.U) (q K)≫p_z=
      originalCobleDVRSecondPhysicalAxisChosenProjection K (v K) b T₀)
    (i : Fin 2) (x : W K) (hx : p_z x∈Z K i)
    (hBase : q K x∈Set.range (j K T₀.r.U)) :
    ∃ S : OriginalCobleWActualEulerNativeRowChoice K A r s (k b) i,
      f K x∈V K (originalCobleWActualEulerNativeChosenRow K S) := by
  obtain ⟨y,hy⟩ := hBase
  let _ : Nontrivial (OriginalCobleDVRSecondCentreAffineRing K (v K) T₀.r.U) :=
    (show PrimeSpectrum (OriginalCobleDVRSecondCentreAffineRing K (v K) T₀.r.U) from y).nontrivial
  obtain ⟨S⟩ := offA_row_nonempty K b T₀ i
  exact ⟨.offA b rfl T₀ S,original_Coble_W_actual_local_native_Euler_row_contains_global_point K (v K)
    T₀.r.U T₀.r.tτ T₀.r.tg (originalCobleDVRSecondPhysicalAxisChosenProjection K (v K) b T₀)
      p_z hP i _ _ S x hx ⟨y,hy⟩⟩

theorem original_Coble_W_actual_Euler_native_row_choices_cover
    (A : D K) (r : Q K A) (s : Qr K A r) (p_z : W K ⟶ Proj (grade K))
    (hA : pullback.snd (AChart K) (q K)≫p_z=originalCobleDVRActualGammaAFiniteEulerProjection K A r)
    (hAxis : ∀ (b : Bool) (T₀ : T K b),pullback.snd (j K T₀.r.U) (q K)≫p_z=
      originalCobleDVRSecondPhysicalAxisChosenProjection K (v K) b T₀)
    (a i : Fin 2) (x : W K) (hx : p_z x∈Z K i)
    (hY : q K x∈(originalCobleStrictTransformIsoSource K).hom ⁻¹ᵁ Z K a) :
    ∃ S : OriginalCobleWActualEulerNativeRowChoice K A r s a i,
      f K x∈V K (originalCobleWActualEulerNativeChosenRow K S) := by
  classical
  by_cases hBase : q K x∈Set.range (AChart K)
  · fin_cases a
    · exact original_Coble_W_actual_GammaA_reciprocal_native_row_contains_axis_point K A r s p_z hA i x hx hBase
    · exact original_Coble_W_actual_GammaA_native_row_contains_axis_point K A r s p_z hA i x hx hBase
  · have hn : q K x∉(AChart K).opensRange := fun h => hBase (Scheme.Hom.mem_opensRange.mp h)
    have hnA : q K x∉(originalCobleStrictTransformIsoSource K).hom ⁻¹ᵁ
        Proj.basicOpen (grade K) (formA K) :=
      (congrArg (fun V => q K x∉V) (originalCobleGammaConormalAChart_range_binary K)).mp hn
    fin_cases a
    · obtain ⟨T₀,hT⟩ := originalCobleDVRSecondPhysicalAxisChosenData_exists K (v K) true (q K x) hY hnA
      have hJ : q K x∈Set.range (j K T₀.r.U) :=
        (congrArg (fun V => q K x∈V) (originalCobleDVRSecondCenterAffineChart_range K (v K) T₀.r.U)).mpr hT
      exact original_Coble_W_actual_offA_native_row_contains_axis_point K A r s p_z true T₀ (hAxis true T₀) i x hx hJ
    · obtain ⟨T₀,hT⟩ := originalCobleDVRSecondPhysicalAxisChosenData_exists K (v K) false (q K x) hY hnA
      have hJ : q K x∈Set.range (j K T₀.r.U) :=
        (congrArg (fun V => q K x∈V) (originalCobleDVRSecondCenterAffineChart_range K (v K) T₀.r.U)).mpr hT
      exact original_Coble_W_actual_offA_native_row_contains_axis_point K A r s p_z false T₀ (hAxis false T₀) i x hx hJ

end EPIPaperISexticProj.E0AlgebraicSpecialization
