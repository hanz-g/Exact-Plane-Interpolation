import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaPatchTauRead
import EPIPaperISexticOriginalCobleDVRSecondActualConormalOldImageRowBasis

/-! Exact quotient coordinates on each original paired patch: the
literal global old morphism kills tau, so the other normalized row
has coefficient y² (resp. x²) relative to the selected actual image.
This is the native quotient, not any abstract rank-one map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev E := (originalCobleStrictTransformIsoSource K).hom
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev I := originalCobleDVRSecondCenter K (v K)
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K)).obj (I K).sheaf
private abbrev O : (G K).Modules := SheafOfModules.unit (G K).ringCatSheaf
private abbrev A₀ := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : A₀ K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : A₀ K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
variable (A : A₀ K) (r : Q K A) (s : P K A r)
private abbrev C (b : Bool) := OriginalCobleDVRSecondActualBalancedGammaAxisPatch K A r s b
private abbrev W {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchOpen K A r s S
private abbrev z {b : Bool} (S : C K A r s b) (i : Fin 2) :=
  originalCobleDVRSecondActualBalancedGammaPatchClass K A r s S i
private abbrev Z (b : Bool) := (E K)⁻¹ᵁ
  Proj.basicOpen (grade K) (MvPolynomial.X (if b then 0 else 1 : Fin 2))
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev D (j : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X j)

private abbrev N : (G K).Modules :=
  (Scheme.Modules.pullback (originalCobleActualStrictTransformInclusion K)).obj
    (originalCobleStrictTransformIdeal K).sheaf
private abbrev p := originalCobleDVRSecondConormalGlobalOldMap K (v K)
private abbrev τ := originalCobleDVRSecondConormalGlobalTauArrow K (v K)
private abbrev hAxis {b : Bool} (S : C K A r s b) : W K A r s S≤Z K b :=
  original_Coble_DVR_second_actual_balanced_Gamma_patch_le_axis K A r s S
private abbrev cf {b : Bool} (S : C K A r s b) (i : Fin 2) : Γ(G K,W K A r s S) :=
  (E K).appLE (D K (k b)) (W K A r s S) (hAxis K A r s S)
    (Proj.awayToSection (grade K) (MvPolynomial.X (k b))
      (TauCeti.MvPolynomial.awayXRatio (R := K) (k b) i))

private theorem self_ratio {b : Bool} (S : C K A r s b) :
    cf K A r s S (k b)=1 := by
  change (E K).appLE (D K (k b)) (W K A r s S) (hAxis K A r s S)
    (Proj.awayToSection (grade K) (MvPolynomial.X (k b))
      (TauCeti.MvPolynomial.awayXRatio (R := K) (k b) (k b)))=1
  rw [TauCeti.MvPolynomial.awayXRatio_self,map_one,map_one]

theorem original_Coble_DVR_second_actual_balanced_Gamma_patch_old_coordinates
    {b : Bool} (S : C K A r s b) (i : Fin 2) :
    (p K).app (W K A r s S) (z K A r s S i) =
      (cf K A r s S i.rev)^2 •
        (p K).app (W K A r s S) (z K A r s S (if b then 1 else 0)) := by
  let V := W K A r s S
  let _ : Module (Γ(G K,V)) Γ(M K,V) := inferInstance
  let _ : Module (Γ(G K,V)) Γ(N K,V) := inferInstance
  let p' := (p K).app V
  have hzero : p' ((τ K).app V (1:Γ(G K,V)))=0 :=
    congrArg (fun f : O K⟶N K => f.app V (1:Γ(G K,V)))
      (original_Coble_DVR_second_actual_conormal_global_chain_zero K (v K))
  have hτ := original_Coble_DVR_second_actual_balanced_Gamma_patch_tau_coordinates K A r s S
  cases b
  · have hSelf : cf K A r s S 1=1 := self_ratio K A r s S
    change (τ K).app V (1:Γ(G K,V))=z K A r s S 1-(cf K A r s S 0)^2 • z K A r s S 0 at hτ
    have hA : p' (z K A r s S 1)-(cf K A r s S 0)^2 • p' (z K A r s S 0)=0 :=
      ((map_sub p'.hom _ _).trans (congrArg (p' (z K A r s S 1)-·)
        (Scheme.Modules.Hom.app_smul (p K) ((cf K A r s S 0)^2) (z K A r s S 0)))).symm.trans
        ((congrArg p'.hom hτ).symm.trans hzero)
    fin_cases i
    · change p' (z K A r s S 0)=(cf K A r s S 1)^2 • p' (z K A r s S 0)
      rw [hSelf,one_pow,one_smul]
    · exact sub_eq_zero.mp hA
  · have hSelf : cf K A r s S 0=1 := self_ratio K A r s S
    change (τ K).app V (1:Γ(G K,V))=(cf K A r s S 1)^2 • z K A r s S 1-z K A r s S 0 at hτ
    have hA : (cf K A r s S 1)^2 • p' (z K A r s S 1)-p' (z K A r s S 0)=0 :=
      ((map_sub p'.hom _ _).trans (congrArg (·-p' (z K A r s S 0))
        (Scheme.Modules.Hom.app_smul (p K) ((cf K A r s S 1)^2) (z K A r s S 1)))).symm.trans
        ((congrArg p'.hom hτ).symm.trans hzero)
    fin_cases i
    · exact (sub_eq_zero.mp hA).symm
    · change p' (z K A r s S 1)=(cf K A r s S 0)^2 • p' (z K A r s S 1)
      rw [hSelf,one_pow,one_smul]

end EPIPaperISexticProj.E0AlgebraicSpecialization
