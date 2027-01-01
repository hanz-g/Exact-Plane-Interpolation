import BiranIIOriginalOrdinarySingletonFatCartesian
import BiranIIOriginalFiniteFirstCanonicalPolynomialReadback
import BiranIINativeWeightedLineOffSupportMap
import BiranIINativePullbackTopUnitNaturality
import BiranIINativeIsoUniversalQuotientLift

/-! The same original fixed first weighted line admits one canonical
polynomial identification BEFORE the ordinary moving singleton and its
order are selected. The actual fat restriction on that weighted line
is precisely the ordinary ideal-power condition on this polynomial.
This is a genuine section-to-polynomial readback; no scheme reorder,
new frame or near-rank equality is used. -/
namespace BiranII.OriginalOrdinarySingletonGlobalPolynomialKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules Scheme.IdealSheafData
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup EPI.PolynomialJet
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.OriginalX0MarkedPointNativeReadback
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeGlobalSelectedDirectionSectionRank
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalOrdinarySingletonOffCenter
open BiranII.OriginalOrdinarySingletonGlobalFrame
open BiranII.OriginalOrdinarySingletonFatCartesian
open BiranII.OriginalFiniteFirstCanonicalPolynomialReadback BiranII.OriginalFinitePlaneCanonicalJetSquare
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeWeightedLineOffSupportMap BiranII.NativePullbackTopUnitNaturality
open BiranII.NativeIsoUniversalQuotientLift
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem app_zero_iff {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (hf : IsIso f) (z : Γ(M,⊤)) :
    f.app ⊤ z = 0 ↔ z = 0 := by
  let _ : IsIso (f.app ⊤) := Scheme.Modules.Hom.isIso_iff_isIso_app.mp hf ⊤
  exact map_eq_zero_iff (f.app ⊤).hom (ConcreteCategory.bijective_of_isIso (f.app ⊤)).1

theorem actual_original_ordinary_singleton_global_polynomial_kernel
    (p : ι → k × k) (hp : Function.Injective p) (nV : ι → ℕ) (D : ℕ) (a : k)
    (hs : MvPolynomial.eval (markCoordinate (a,0)) (ordinarySingletonSeparator p) ≠ 0)
    (v : Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶
      (originalFiniteProjectiveCenter p).blowup)
    (hPB : IsPullback (𝟙 (Spec (CommRingCat.of (ordinarySingletonRing p a)))) v
      (ordinarySingletonPlaneChart p a) (originalFiniteProjectiveCenter p).blowupToBase)
    (hv : v ≫ (originalFiniteProjectiveCenter p).blowupToBase = ordinarySingletonPlaneChart p a) :
    let β := (originalFiniteProjectiveCenter p).blowupToBase
    let H := originalFiniteProjectiveExceptionalWeight p nV
    let D₀ := Proj.twistingSheaf (grade k) (D : ℤ)
    let Q := (Scheme.Modules.pullback β).obj D₀
    let L := originalFiniteProjectiveWeightedLine p nV D
    let _ : (originalFiniteProjectiveCenter p).blowup.Over (Spec (CommRingCat.of k)) :=
      ⟨originalGlobalFirstGround p⟩
    ∃ E : Γ(L,⊤) ≃ₗ[k] LinearMap.ker (BiranII.atSites nV p (D+1)),
      (∀ σ : Γ(L,⊤), (nativeIdealLineMultiplication H Q).app ⊤ σ =
        actualNativePullSection β D₀ ⊤
          (Proj.toTwistingSheaf (grade k) (rfl : (D : ℤ) = D) ⊤
            (formsOfJetCoefficients D (E σ).val))) ∧
      ∀ (t : k) (n : ℕ) (σ : Γ(L,⊤)),
        (nativePushPullLineUnit ((originalOrdinarySingletonMark p a hs v t).ker^n).subschemeι L).app ⊤ σ = 0 ↔
          polynomial k (D+1) (E σ).val ∈ markedIdeal (a,t)^n := by
  classical
  intro β H D₀ Q L ovY
  let _ : (originalFiniteProjectiveCenter p).blowup.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨E,hRead⟩ :=
    (show ReadAt (Y := originalPlane k) (Proj.toSpecCoeff (grade k))
      (fun j => originalPointX₀ (p j).1 (p j).2) D₀ nV p D
      (fun c => Proj.toTwistingSheaf (grade k) (rfl : (D : ℤ) = D) ⊤ (formsOfJetCoefficients D c)) from
      actual_original_finite_first_canonical_polynomial_readback p hp nV D)
  refine ⟨E,hRead,?_⟩
  let xs : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  have hx (j : Fin 3) : xs j ∈ grade k 1 := MvPolynomial.X_mem_homogeneousSubmodule j
  have hCov : (⨆ j, Proj.basicOpen (grade k) (xs j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade k) xs (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  have hD : HasNativeCofinalFrames D₀ := proj_hasNativeCofinalFrames xs hx hCov (D : ℤ)
  have hQ : HasNativeCofinalFrames Q := pullback_hasNativeCofinalFrames β D₀ hD
  intro t n σ
  let m := originalOrdinarySingletonMark p a hs v t
  let g := originalPointX₀ a t
  let K := m.ker ^ n
  let J := g.ker ^ n
  obtain ⟨_,_,_,e,he,_,hOff,hSquare⟩ :=
    actual_original_ordinary_singleton_fat_cartesian p a hs v hPB hv t n
  let F := formsOfJetCoefficients D (E σ).val
  let Fsec : Γ(D₀,⊤) := Proj.toTwistingSheaf (grade k) (rfl : (D : ℤ) = D) ⊤ F
  let μ := nativeIdealLineMultiplication H Q
  let μi := (Scheme.Modules.pullback K.subschemeι).map μ
  have hμ : IsIso μi :=
    actual_native_weighted_line_mul_pullback_isIso_off_support H Q hQ K.subschemeι (hOff nV)
  let σ₀ := actualNativePullSection K.subschemeι L ⊤ σ
  let σ₁ := actualNativePullSection K.subschemeι Q ⊤ (actualNativePullSection β D₀ ⊤ Fsec)
  have h1 : μi.app ⊤ σ₀ = σ₁ :=
    (actual_native_pullback_top_unit_naturality K.subschemeι μ σ).trans
      (congrArg (actualNativePullSection K.subschemeι Q ⊤) (hRead σ))
  have hz₁ : σ₀ = 0 ↔ σ₁ = 0 := by
    have h : σ₀ = 0 ↔ μi.app ⊤ σ₀ = 0 := (app_zero_iff μi hμ σ₀).symm
    exact h.trans (by
      rw [h1]
      exact Iff.rfl)
  let T := (Scheme.Modules.pullback J.subschemeι).obj D₀
  let C := actualNativeTopSquareModuleIso β K.subschemeι e.hom J.subschemeι he D₀ T (Iso.refl T)
  let τ := actualNativePullSection J.subschemeι D₀ ⊤ Fsec
  let τ' := actualNativePullSection e.hom T ⊤ τ
  have h2 : C.hom.app ⊤ σ₁ = τ' := hSquare D₀ Fsec
  have hz₂ : σ₁ = 0 ↔ τ' = 0 := by
    have h : σ₁ = 0 ↔ C.hom.app ⊤ σ₁ = 0 :=
      (app_zero_iff C.hom C.isIso_hom σ₁).symm
    exact h.trans (by
      rw [h2]
      exact Iff.rfl)
  let U := nativeActualIsoPushPullUnit e T
  have hz₃ : τ' = 0 ↔ τ = 0 := app_zero_iff U.hom U.isIso_hom τ
  obtain ⟨eJet,hJet⟩ := actual_original_canonical_plane_fat_evaluation k D (a,t) n
  have h3 : eJet τ = Ideal.Quotient.mk (markedIdeal (a,t)^n)
      (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val) := hJet F
  have hPoly : TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val =
      polynomial k (D+1) (E σ).val :=
    congrArg (fun z : BoundedPlane k D => z.val)
      ((homogeneousChartEquiv k D).apply_symm_apply (bounded k D (E σ).val))
  have hz₄ : τ = 0 ↔ polynomial k (D+1) (E σ).val ∈ markedIdeal (a,t)^n := by
    have hJZ : eJet τ = 0 ↔ τ = 0 := map_eq_zero_iff eJet eJet.injective
    exact hJZ.symm.trans (by rw [h3,hPoly,Ideal.Quotient.eq_zero_iff_mem])
  exact hz₁.trans (hz₂.trans (hz₃.trans hz₄))

end
end BiranII.OriginalOrdinarySingletonGlobalPolynomialKernel
