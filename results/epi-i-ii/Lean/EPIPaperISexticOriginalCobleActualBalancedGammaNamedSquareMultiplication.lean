import EPIPaperISexticOriginalCobleActualBalancedGammaNamedTwistFrames

/-! Actual homogeneous multiplication O_Gamma(2) → O_Gamma(4) by
the literal binary monomials X_i² on the original normalization. The
native chart scalar is precisely the same pulled ordered fraction
squared, using the existing verified homogeneous Proj multiplication
and the genuine native pullback functor. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization Scheme.Modules
open EPI.ProjSignedHomogeneousShift EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev E := (originalCobleStrictTransformIsoSource K).hom
private abbrev S := Proj (grade K)
private abbrev X (i : Fin 2) : Poly K := MvPolynomial.X i
private abbrev D (i : Fin 2) := Proj.basicOpen (grade K) (X K i)
private abbrev hx (i : Fin 2) : X K i∈grade K 1 := MvPolynomial.isHomogeneous_X K i
private abbrev T (n : ℤ) := Proj.twistingSheaf (grade K) n
private abbrev L (n : ℤ) := originalCobleActualBalancedGammaNamedLine K n
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev Z := originalCobleActualBalancedGammaAxisOpen K

omit [CharZero K] [IsAlgClosed K] in
private theorem hsq (i : Fin 2) : (X K i)^2∈grade K 2 := by
  simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using SetLike.pow_mem_graded 2 (hx K i)

private abbrev ratio (j i : Fin 2) : Γ(S K,D K j) :=
  Proj.awayToSection (grade K) (X K j) (TauCeti.MvPolynomial.awayXRatio (R := K) j i)
private abbrev m (i : Fin 2) : T K 2⟶T K 4 := signedHomogeneousShift (grade K) ((X K i)^2) (hsq K i) 2
private abbrev gen (n : ℤ) (j : Fin 2) :=
  Proj.twistingSheaf.epiThinChartGenerator n (X K j) (hx K j) (D K j) le_rfl

omit [CharZero K] [IsAlgClosed K] in
private theorem chart_coeff_square (i j : Fin 2) :
    signedHomogeneousChartCoeff (grade K) ((X K i)^2) (hsq K i) (hx K j) (D K j) le_rfl =
      (ratio K j i)^2 := by
  have H := signedHomogeneousChartCoeff_pow (grade K) (X K i) (hx K i)
    (hx K j) (D K j) le_rfl 2 (hsq K i)
  have h : signedHomogeneousChartCoeff (grade K) (X K i) (hx K i)
      (hx K j) (D K j) le_rfl=ratio K j i := by
    change (S K).presheaf.map (homOfLE (le_rfl : D K j≤D K j)).op (ratio K j i)=ratio K j i
    have hj : homOfLE (le_rfl : D K j≤D K j)=𝟙 (D K j) := Subsingleton.elim _ _
    rw [hj,op_id]
    exact ConcreteCategory.congr_hom ((S K).presheaf.map_id (op (D K j))) (ratio K j i)
  exact H.trans (congrArg (·^2) h)

omit [CharZero K] [IsAlgClosed K] in
private theorem chart_mul_read (i j : Fin 2) :
    (m K i).app (D K j) (gen K 2 j)=(ratio K j i)^2 • gen K 4 j :=
  (signedHomogeneousShift_on_chart_frame (grade K) ((X K i)^2) (hsq K i)
    (hx K j) (D K j) le_rfl 2).trans (congrArg (· • gen K 4 j) (chart_coeff_square K i j))

def originalCobleActualBalancedGammaNamedSquareMultiplication (i : Fin 2) : L K 2⟶L K 4 :=
  (Scheme.Modules.pullback (E K)).map (m K i)

theorem original_Coble_actual_balanced_Gamma_named_square_multiplication_chart_read
    (i : Fin 2) (b : Bool) (V : (G K).Opens) (hV : V≤Z K b) :
    (originalCobleActualBalancedGammaNamedSquareMultiplication K i).app V
      ((L K 2).presheaf.map (homOfLE hV).op (originalCobleActualBalancedGammaNamedAxisSection K 2 b)) =
      ((E K).appLE (D K (k b)) V hV (ratio K (k b) i))^2 •
        (L K 4).presheaf.map (homOfLE hV).op (originalCobleActualBalancedGammaNamedAxisSection K 4 b) := by
  let p := E K
  let U := D K (k b)
  let m' := originalCobleActualBalancedGammaNamedSquareMultiplication K i
  let a := ratio K (k b) i
  let s := gen K 2 (k b)
  let t := gen K 4 (k b)
  let j : V⟶Z K b := homOfLE hV
  have hL (n : ℤ) : (L K n).presheaf.map j.op (originalCobleActualBalancedGammaNamedAxisSection K n b) =
      actualNativePullSectionLE p (T K n) U V hV (gen K n (k b)) :=
    actual_native_signed_model_factor_section_restrict (grade K) p n (hx K (k b)) (Z K b) le_rfl V hV
  have hM : m'.app V (actualNativePullSectionLE p (T K 2) U V hV s) =
      actualNativePullSectionLE p (T K 4) U V hV ((m K i).app U s) := by
    unfold actualNativePullSectionLE
    exact (ConcreteCategory.congr_hom (m'.mapPresheaf.naturality j.op)
      (actualNativePullSection p (T K 2) U s)).trans
      (congrArg ((L K 4).presheaf.map j.op).hom (actual_native_pull_section_map p (m K i) U s))
  have hS : actualNativePullSectionLE p (T K 4) U V hV (a^2 • t)=
      (p.appLE U V hV a)^2 • actualNativePullSectionLE p (T K 4) U V hV t := by
    unfold actualNativePullSectionLE
    rw [actualNativePullSection_mul,Scheme.Modules.map_smul]
    have h : (G K).presheaf.map j.op (p.app U (a^2))=(p.appLE U V hV a)^2 := by
      change p.appLE U V hV (a^2)=(p.appLE U V hV a)^2
      exact map_pow (p.appLE U V hV).hom _ _
    exact congrArg (· • (L K 4).presheaf.map j.op (actualNativePullSection p (T K 4) U t)) h
  exact (congrArg (m'.app V).hom (hL 2)).trans
    (hM.trans ((congrArg (actualNativePullSectionLE p (T K 4) U V hV)
      (chart_mul_read K i (k b))).trans (hS.trans (congrArg ((p.appLE U V hV a)^2 • ·) (hL 4).symm))))

theorem original_Coble_actual_balanced_Gamma_named_square_multiplication_same_axis
    (b : Bool) (V : (G K).Opens) (hV : V≤Z K b) :
    (originalCobleActualBalancedGammaNamedSquareMultiplication K (k b)).app V
      ((L K 2).presheaf.map (homOfLE hV).op (originalCobleActualBalancedGammaNamedAxisSection K 2 b)) =
      (L K 4).presheaf.map (homOfLE hV).op (originalCobleActualBalancedGammaNamedAxisSection K 4 b) := by
  have h := original_Coble_actual_balanced_Gamma_named_square_multiplication_chart_read K (k b) b V hV
  have hR : (E K).appLE (D K (k b)) V hV (ratio K (k b) (k b))=1 := by
    unfold ratio
    rw [TauCeti.MvPolynomial.awayXRatio_self,map_one,map_one]
  rw [hR,one_pow,one_smul] at h
  exact h

end EPIPaperISexticProj.E0AlgebraicSpecialization
