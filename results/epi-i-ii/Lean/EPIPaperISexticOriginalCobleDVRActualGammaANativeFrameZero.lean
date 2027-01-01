import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonDefsTau
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees HomogeneousLocalization BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev B := originalCobleActualGammaAFiniteEulerRing K (C K)
private abbrev ψ := originalCobleActualGammaAFiniteEulerCoeff K (C K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev u₀ := originalCobleDVRActualGammaAFrameNativeRadius K
private abbrev F₀ := originalCobleDVRActualGammaAFrameNativeF K
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev X₀ := originalCobleDVRPlane_X₀Open K


private theorem residual_mem_of_two_mem {A : Type u} [CommRing A] (J : Ideal A)
    (F u g τ H : A) (he : F-u^2*g=τ*H) (hg : g∈J) (ht : τ∈J) : F∈J :=
  (congrArg (fun z => z∈J) (sub_eq_iff_eq_add.mp he)).mpr
    (J.add_mem (Ideal.mul_mem_right H J ht) (J.mul_mem_left (u^2) hg))

theorem originalCobleDVRActualGammaAFrame_native_F_and_tau_zero (A : D K) :
    ψ K (F₀ K)=0 ∧ ψ K (τ K)=0 := by
  let p : B K →+* SrcA K := ψ K
  let J := p.ker
  have hg : A.g∈J :=
    (congrArg (fun I : Ideal (B K) => A.g∈I) A.kernel).mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have ht : τ K∈J :=
    (congrArg (fun I : Ideal (B K) => τ K∈I) A.kernel).mpr
      (Ideal.subset_span (Set.mem_insert _ _))
  have hF : F₀ K∈J := residual_mem_of_two_mem J (F₀ K) (u₀ K) A.g (τ K) A.H A.residual hg ht
  exact ⟨RingHom.mem_ker.mp hF,RingHom.mem_ker.mp ht⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
