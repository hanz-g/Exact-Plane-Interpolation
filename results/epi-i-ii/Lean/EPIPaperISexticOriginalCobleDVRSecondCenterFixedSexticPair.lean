import EPIPaperISexticOriginalCobleDVRSecondCentreEveryOldRegularPair
import EPIPaperISexticOriginalCobleDVRPlaneSexticActualOverlap

/-! Use the fixed original relative homogeneous sextic as the actual
chosen lift of the old Cartier generator on a punctured affine chart.
This does not replace it by a noncanonical lift of the same residue. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev X := Proj (originalCobleDVRPlaneGrading K)
private abbrev π := originalCobleDVRFirstProjection K v
private abbrev P (i : Fin 3) := Proj.basicOpen (originalCobleDVRPlaneGrading K) (MvPolynomial.X i)
private abbrev J := originalCobleDVRSecondCenter K v
private abbrev τ (U : (Y K v).affineOpens) := originalCobleDVRSecondAffineTau K v U
private abbrev R (U : (Y K v).affineOpens) := originalCobleDVRSecondAffineReduction K v U
private abbrev W (U : (Y K v).affineOpens) := originalCobleDVRSecondAffineOldOpen K v U

abbrev originalCobleDVRFirstFixedSexticOnAffine (i : Fin 3) (U : (Y K v).affineOpens)
    (V : (X K).Opens) (hV : V ≤ P K i) (hU : U.val ≤ (π K v) ⁻¹ᵁ V) :
    Γ(Y K v,U.val) :=
  (π K v).appLE V U.val hU (originalCobleDVRPlaneSexticOnActualSubopen K i V hV)

theorem originalCobleDVRSecondCenter_fixed_sextic_tau_native_pair
    (i : Fin 3) (U : (Y K v).affineOpens)
    (V : (X K).Opens) (hV : V ≤ P K i) (hU : U.val ≤ (π K v) ⁻¹ᵁ V)
    (hΓ : (originalCobleStrictTransformIdeal K).ideal (W K v U) =
      Ideal.span (Set.singleton (R K v U (originalCobleDVRFirstFixedSexticOnAffine K v i U V hV hU))))
    (hReg : IsRegular (R K v U (originalCobleDVRFirstFixedSexticOnAffine K v i U V hV hU))) :
    let F := originalCobleDVRFirstFixedSexticOnAffine K v i U V hV hU
    let a := τ K v U
    (J K v).ideal U = Ideal.span (insert a (Set.singleton F)) ∧ IsRegular a ∧
      (∀ z : Γ(Y K v,U.val), F*z ∈ Ideal.span (Set.singleton a) → z ∈ Ideal.span (Set.singleton a)) ∧
      (∀ z : Γ(Y K v,U.val), a*z ∈ Ideal.span (Set.singleton F) → z ∈ Ideal.span (Set.singleton F)) := by
  let A := Γ(Y K v,U.val)
  let F := originalCobleDVRFirstFixedSexticOnAffine K v i U V hV hU
  let a := τ K v U
  let f := R K v U
  let I := Ideal.span (Set.singleton a)
  let B := Ideal.span (Set.singleton (f F))
  have hKer : RingHom.ker f = I := originalCobleDVRSecondAffineReduction_kernel K v U
  have hC : (J K v).ideal U = B.comap f :=
    (originalCobleDVRSecondAffineCenter_comap K v U).trans (congrArg (fun j => j.comap f) hΓ)
  have hSurj := originalCobleDVRSecondAffineReduction_surjective K v U
  have hA : IsRegular a := originalCobleDVRFirst_everyOpen_tau_regular K v U.val
  have hP : (J K v).ideal U = Ideal.span (insert a (Set.singleton F)) := by
    rw [hC]
    apply le_antisymm
    · intro x hx
      change f x ∈ B at hx
      obtain ⟨j,hj⟩ := Ideal.mem_span_singleton.mp hx
      obtain ⟨y,hy⟩ := hSurj j
      have hN : f (x-F*y) = 0 :=
        (map_sub f x (F*y)).trans
          ((congrArg₂ (· - ·) hj ((map_mul f F y).trans (congrArg (fun z => f F*z) hy))).trans
            (sub_self _))
      have hm : x-F*y ∈ I := hKer ▸ (RingHom.mem_ker.mpr hN)
      obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hm
      apply Ideal.mem_span_pair.mpr
      refine ⟨z,y,?_⟩
      calc
        _ = a*z+F*y := by ring
        _ = (x-F*y)+F*y := congrArg (fun t : A => t+F*y) hz.symm
        _ = _ := sub_add_cancel _ _
    · apply Ideal.span_le.mpr
      intro x hx
      rcases Set.mem_insert_iff.mp hx with h|h
      · subst x
        have ha : a ∈ RingHom.ker f :=
          hKer.symm ▸ (Ideal.mem_span_singleton_self a : a∈I)
        exact (congrArg (fun z => z ∈ B) (RingHom.mem_ker.mp ha)).mpr B.zero_mem
      · have hx' : x = F := Set.mem_singleton_iff.mp h
        subst x
        exact Ideal.mem_span_singleton_self (f F)
  have hF (x : A) (hx : F*x ∈ I) : x ∈ I := by
    have hz : f (F*x) = 0 := RingHom.mem_ker.mp (hKer.symm ▸ hx)
    have hx0 : f x = 0 :=
      hReg.left (((map_mul f F x).symm.trans hz).trans (mul_zero (f F)).symm)
    exact hKer ▸ (RingHom.mem_ker.mpr hx0)
  refine ⟨hP,hA,hF,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (hF z (Ideal.mem_span_singleton.mpr ⟨x,hz.symm⟩))
  exact Ideal.mem_span_singleton.mpr ⟨w,hA.left (hz.trans ((congrArg (fun z : A => F*z) hw).trans (by ring)))⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
