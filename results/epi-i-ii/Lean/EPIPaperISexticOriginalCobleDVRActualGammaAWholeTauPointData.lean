import EPIPaperISexticOriginalCobleDVRActualGammaAWholeTauEulerRows
import EPIPaperISexticOriginalCobleDVRActualGammaAWholeTauDenseAccess
import EPIPaperISexticOriginalCobleDVRSecondWOrderedTauRingRead

/-! Actual localized native row data on the whole original Γ_A. Both
ordered binary chart maps are read into the *same* principal localization
of the same τ native quotient. The actual row scale and common scalar
map are retained before passing to projective maps. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev B (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev H (A : D K) := standardBinaryChartRing (B K A) 0
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev N (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAWholeTauRing K A Q
private abbrev L (A : D K) (Q : Q₀ K A) := OriginalCobleDVRActualGammaAWholeTauLocalization K A Q
private abbrev w (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAWholeTauRatio K A Q
private abbrev ℓ (A : D K) (Q : Q₀ K A) : N K A Q →+* L K A Q := algebraMap _ _
private abbrev b (A : D K) (Q : Q₀ K A) := nativeExceptionalChartBase (I K A) Q.t
private abbrev y (A : D K) := Ideal.Quotient.mk (I K A) (originalCobleDVRActualGammaAFrameUnitSection K A A.y)
private abbrev x (A : D K) := originalCobleDVRActualGammaAReciprocalCoordinate K A

def originalCobleDVRActualGammaAWholeTauPointRingMap
    (A : D K) (Q : Q₀ K A) (s : actualReesIndex (I K A))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K (v K) (U K A) Q.t s) :
    H K A →+* L K A Q :=
  (ℓ K A Q).comp (originalCobleDVRSecondWOrderedTauRingRead K (v K) (U K A) Q.t s R)

theorem originalCobleDVRActualGammaAWholeTauPointRingMap_coeff
    (A : D K) (Q : Q₀ K A) (s : actualReesIndex (I K A))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K (v K) (U K A) Q.t s)
    (c : B K A) :
    originalCobleDVRActualGammaAWholeTauPointRingMap K A Q s R (algebraMap (B K A) (H K A) c)=
      ℓ K A Q (b K A Q c) :=
  congrArg (ℓ K A Q) (originalCobleDVRSecondWOrderedTauRingRead_coeff K (v K) (U K A) Q.t s R c)

theorem originalCobleDVRActualGammaAWholeTauPointRingMap_ratio
    (A : D K) (Q : Q₀ K A) (s : actualReesIndex (I K A))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K (v K) (U K A) Q.t s) :
    originalCobleDVRActualGammaAWholeTauPointRingMap K A Q s R
      (TauCeti.MvPolynomial.awayXRatio (R := B K A) (0 : Fin 2) (1 : Fin 2))=
      ℓ K A Q (nativeExceptionalChartQuotient (I K A) Q.t (reesChartRatio (I K A) Q.t s)) :=
  congrArg (ℓ K A Q) (originalCobleDVRSecondWOrderedTauRingRead_ratio K (v K) (U K A) Q.t s R)

private theorem map_true_row_scale {A R : Type u} [CommRing A] [CommRing R]
    (f : A→+*R) (x y w r : A) (h₀ : x^2*r-1=y^2*w) (h₁ : r=y^2*(1+y^2*w)) :
    (f x)^2*f r-1=(f y)^2*f w ∧ f r=(f y)^2*(1+(f y)^2*f w) := by
  constructor
  · simpa only [map_sub,map_mul,map_pow,map_one] using congrArg f h₀
  · simpa only [map_mul,map_pow,map_add,map_one] using congrArg f h₁

theorem originalCobleDVRActualGammaAWholeTauPointData
    (A : D K) (Q : Q₀ K A) (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q) :
    let k₀ := originalCobleDVRActualGammaAWholeTauPointRingMap K A Q Q.s Q.R
    let k₁ := originalCobleDVRActualGammaAWholeTauPointRingMap K A Q P.s P.R
    let X := TauCeti.MvPolynomial.awayXRatio (R := B K A) (0 : Fin 2) (1 : Fin 2)
    let δ₀ := originalCobleDVRActualGammaAFiniteEulerDelta K A
    let δ₁ := (x K A)^2
    ∃ u : (L K A Q)ˣ,
      (u : L K A Q)=(ℓ K A Q (b K A Q (y K A)))^2 ∧
      IsUnit (k₀ X) ∧
      k₁ (algebraMap (B K A) (H K A) δ₁)*k₁ X-1=(u : L K A Q)*k₀ X ∧
      k₁ X=(u : L K A Q)*(1+k₀ (algebraMap (B K A) (H K A) δ₀)*k₀ X) ∧
      ∀ c : B K A, k₁ (algebraMap (B K A) (H K A) c)=k₀ (algebraMap (B K A) (H K A) c) := by
  let k₀ := originalCobleDVRActualGammaAWholeTauPointRingMap K A Q Q.s Q.R
  let k₁ := originalCobleDVRActualGammaAWholeTauPointRingMap K A Q P.s P.R
  let z : H K A := TauCeti.MvPolynomial.awayXRatio (R := B K A) 0 1
  let r := nativeExceptionalChartQuotient (I K A) Q.t (reesChartRatio (I K A) Q.t P.s)
  let p := ℓ K A Q
  let X := b K A Q (x K A)
  let Y := b K A Q (y K A)
  obtain ⟨hL,hM,hU⟩ := originalCobleDVRActualGammaA_whole_native_tau_Euler_rows K A Q P
  obtain ⟨hL',hM'⟩ := map_true_row_scale p X Y (w K A Q) r hL hM
  let u := (hU.map p).unit
  have hu : (u : L K A Q)=(p Y)^2 := (hU.map p).unit_spec.trans (map_pow p Y 2)
  have hr₀ : k₀ z=p (w K A Q) := originalCobleDVRActualGammaAWholeTauPointRingMap_ratio K A Q Q.s Q.R
  have hr₁ : k₁ z=p r := originalCobleDVRActualGammaAWholeTauPointRingMap_ratio K A Q P.s P.R
  have hk₀ (c : B K A) : k₀ (algebraMap (B K A) (H K A) c)=p (b K A Q c) :=
    originalCobleDVRActualGammaAWholeTauPointRingMap_coeff K A Q Q.s Q.R c
  have hk₁ (c : B K A) : k₁ (algebraMap (B K A) (H K A) c)=p (b K A Q c) :=
    originalCobleDVRActualGammaAWholeTauPointRingMap_coeff K A Q P.s P.R c
  have hδ : originalCobleDVRActualGammaAFiniteEulerDelta K A=(y K A)^2 :=
    map_pow (Ideal.Quotient.mk (I K A)) _ _
  have hd₀ : k₀ (algebraMap (B K A) (H K A) (originalCobleDVRActualGammaAFiniteEulerDelta K A))=(p Y)^2 :=
    (hk₀ _).trans ((congrArg (p.comp (b K A Q)) hδ).trans (map_pow (p.comp (b K A Q)) (y K A) 2))
  have hd₁ : k₁ (algebraMap (B K A) (H K A) ((x K A)^2))=(p X)^2 :=
    (hk₁ _).trans (map_pow (p.comp (b K A Q)) (x K A) 2)
  have hw : IsUnit (k₀ z) := (congrArg IsUnit hr₀).mpr
    (IsLocalization.Away.algebraMap_isUnit (S := L K A Q) (w K A Q))
  have hL'' : k₁ (algebraMap (B K A) (H K A) ((x K A)^2))*k₁ z-1=(u : L K A Q)*k₀ z := by
    rw [hd₁,hr₁,hu,hr₀]
    exact hL'
  have hM'' : k₁ z=(u : L K A Q)*(1+k₀ (algebraMap (B K A) (H K A)
      (originalCobleDVRActualGammaAFiniteEulerDelta K A))*k₀ z) := by
    rw [hr₁,hu,hd₀,hr₀]
    exact hM'
  exact ⟨u,hu,hw,hL'',hM'',fun c => (hk₁ c).trans (hk₀ c).symm⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
