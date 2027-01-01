import BiranIIActualOriginalMarkedStagePrimitiveGram
import BiranIIActualOriginalOrdinarySurfaceAllSignedHTwo
import BiranIIActualOriginalPlaneTotalTransformBase

/-! Paper II, Proposition 4.3. The actual fixed finite marked plane blowup tower, with arbitrary
further rational marks on each actual preceding surface. Its total hyperplane and exceptional
classes are the literal pullbacks and actual new marked Cartier divisor classes. No second
geometric model or numerical lattice is used. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Literal original finite blowup chain, allowing each new mark to
lie on the preceding exceptional divisors. Finite batches with a
single point already encode arbitrary individual blowups. -/
inductive OriginalMarkedPlaneTower (k : Type u) [Field k] :
    (X : Scheme.{u}) → (X ⟶ Spec (CommRingCat.of k)) → ℕ → Type (u+1) where
  | base : OriginalMarkedPlaneTower k (originalPlane k)
      (Proj.toSpecCoeff (grade k)) 0
  | step {Y : Scheme.{u}} {π : Y ⟶ Spec (.of k)} {n r : ℕ}
      (T : OriginalMarkedPlaneTower k Y π n)
      (m : Fin r → (Spec (.of k) ⟶ Y))
      (hp : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
      (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
      OriginalMarkedPlaneTower k (⨅ i, (m i).ker : Y.IdealSheafData).blowup
        ((⨅ i, (m i).ker : Y.IdealSheafData).blowupToBase ≫ π) (n+r)

/-- The actual line classes associated to this precise chain, with the
earlier exceptional classes pulled back as total transforms. -/
inductive OriginalMarkedTotalTransformRoster (k : Type u) [Field k] :
    {X : Scheme.{u}} → {π : X ⟶ Spec (CommRingCat.of k)} → {n : ℕ} →
    OriginalMarkedPlaneTower k X π n → LineBundleClass X →
      (Fin n → LineBundleClass X) → Prop where
  | base : OriginalMarkedTotalTransformRoster k (OriginalMarkedPlaneTower.base (k := k))
      (originalPlaneHyperplaneClass k) (fun i : Fin 0 => Fin.elim0 i)
  | step {Y : Scheme.{u}} {π : Y ⟶ Spec (.of k)} {n r : ℕ}
      {T : OriginalMarkedPlaneTower k Y π n}
      {m : Fin r → (Spec (.of k) ⟶ Y)}
      {hp : ∀ i, m i ≫ π = 𝟙 (Spec (.of k))}
      {distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))}
      {H : LineBundleClass Y} {E : Fin n → LineBundleClass Y}
      (hPrior : OriginalMarkedTotalTransformRoster k T H E)
      (hCart : ∀ i, ((m i).ker.comap
        (⨅ j, (m j).ker : Y.IdealSheafData).blowupToBase).IsEffectiveCartier) :
      OriginalMarkedTotalTransformRoster k (OriginalMarkedPlaneTower.step T m hp distinct)
        (LineBundleClass.pullback (⨅ j, (m j).ker : Y.IdealSheafData).blowupToBase H)
        (Fin.addCases
          (fun i => LineBundleClass.pullback (⨅ j, (m j).ker : Y.IdealSheafData).blowupToBase (E i))
          (fun j => (mk (hCart j).toInvertibleSheaf)⁻¹))

/-- Actual primitive form, generation and top cohomology on the given
scheme and given integral classes. This is an induction statement, not
a new geometric or lattice structure. The sign is D=dH-Σm_i E_i. -/
def OriginalTotalTransformBasisInput (k : Type u) [Field k] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) (n : ℕ) (H : LineBundleClass X)
    (E : Fin n → LineBundleClass X) : Prop :=
  let _ : X.Over (Spec (.of k)) := ⟨π⟩
  IsIntegral X ∧ IsProper π ∧ SmoothOfRelativeDimension 2 π ∧ X.IsProjectiveOver k ∧
    (∀ a : LineBundleClass X, ∃ (d : ℤ) (w : Fin n → ℤ),
      a = H^d * ∏ i, E i ^ (-w i)) ∧
    classIntersectionNumber k X H H = 1 ∧
    (∀ i, classIntersectionNumber k X H (E i) = 0) ∧
    (∀ i, classIntersectionNumber k X (E i) (E i) = -1) ∧
    (∀ i j, i ≠ j → classIntersectionNumber k X (E i) (E j) = 0) ∧
    ∀ (d : ℤ), -2 ≤ d → ∀ (w : Fin n → ℤ) (L : InvertibleSheaf X),
      mk L = H^d * (∏ i, E i ^ (-w i)) → Subsingleton (Cohomology L.obj 2)

/-- Genuine one-stage extension of the previous total-transform basis.
The new line classes are the actual old pullbacks and the actual new
Cartier inverses. No degree or sign restriction on the marked weights. -/
theorem actual_original_marked_stage_extend_total_transform_basis
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) {n : ℕ}
    (H₀ : LineBundleClass Y) (E₀ : Fin n → LineBundleClass Y)
    (hPrior : OriginalTotalTransformBasisInput k π n H₀ E₀)
    {r : ℕ} (m : Fin r → (Spec (.of k) ⟶ Y))
    (hp : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let _X := I.blowup
    let β := I.blowupToBase
    ∃ hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier,
      OriginalTotalTransformBasisInput k (β ≫ π) (n+r)
        (LineBundleClass.pullback β H₀)
        (Fin.addCases (fun i => LineBundleClass.pullback β (E₀ i))
          (fun j => (mk (hCart j).toInvertibleSheaf)⁻¹)) := by
  classical
  intro I X β
  let _ : Y.Over (Spec (.of k)) := ⟨π⟩
  let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
  unfold OriginalTotalTransformBasisInput at hPrior
  obtain ⟨hIntY,hProperY,hSmoothY,hProjY,hGenY,hSelfY,hCrossY,hDiagY,hOtherY,hTwoY⟩ := hPrior
  let _ : IsIntegral Y := hIntY
  let _ : IsProper π := hProperY
  let _ : SmoothOfRelativeDimension 2 π := hSmoothY
  let _ : Y.IsProjectiveOver k := hProjY
  let Q : InvertibleSheaf Y := InvertibleSheaf.trivial Y
  have hQClass : mk Q = H₀ ^ (0 : ℤ) * ∏ i : Fin n, E₀ i ^ (-(0 : ℤ)) := by
    simp [Q]
  have hQTwo := hTwoY 0 (by omega) (fun _ => 0) Q hQClass
  obtain ⟨hCart,hIntX,hProperX,hSmoothX,hProjX,_hTwoX⟩ :=
    actual_original_ordinary_surface_all_signed_hTwo π hProjY m hp distinct Q hQTwo
  obtain ⟨hCartG,hGenX⟩ := actual_original_marked_stage_picard_generation π m hp distinct
  have hCartGEq : hCartG = hCart := Subsingleton.elim _ _
  subst hCartG
  obtain ⟨hCartP,hPair⟩ := actual_original_marked_stage_primitive_gram π m hp distinct
  have hCartPEq : hCartP = hCart := Subsingleton.elim _ _
  subst hCartP
  obtain ⟨hPB,hCross,hDiag,hOther⟩ := hPair
  let A (j : Fin r) : LineBundleClass X := mk (hCart j).toInvertibleSheaf
  let H := LineBundleClass.pullback β H₀
  let E : Fin (n+r) → LineBundleClass X :=
    Fin.addCases (fun i => LineBundleClass.pullback β (E₀ i)) (fun j => (A j)⁻¹)
  have hLeft (i : Fin n) : E (Fin.castAdd r i) = LineBundleClass.pullback β (E₀ i) :=
    Fin.addCases_left i
  have hRight (j : Fin r) : E (Fin.natAdd n j) = (A j)⁻¹ := Fin.addCases_right j
  have hSplit (i : Fin (n+r)) :
      (∃ a : Fin n, i = Fin.castAdd r a) ∨ (∃ b : Fin r, i = Fin.natAdd n b) :=
    Fin.addCases (fun a => Or.inl ⟨a,rfl⟩) (fun b => Or.inr ⟨b,rfl⟩) i
  have hFactor (d : ℤ) (w : Fin (n+r) → ℤ) :
      H^d * (∏ i, E i ^ (-w i)) =
        LineBundleClass.pullback β
          (H₀^d * ∏ i : Fin n, E₀ i ^ (-w (Fin.castAdd r i))) *
        ∏ j : Fin r, A j ^ w (Fin.natAdd n j) := by
    have hpProd : LineBundleClass.pullback β (∏ i : Fin n, E₀ i ^ (-w (Fin.castAdd r i))) =
        ∏ i : Fin n, LineBundleClass.pullback β (E₀ i ^ (-w (Fin.castAdd r i))) :=
      map_prod (LineBundleClass.pullbackHom β) (fun i => E₀ i ^ (-w (Fin.castAdd r i))) Finset.univ
    rw [Fin.prod_univ_add,LineBundleClass.pullback_mul,LineBundleClass.pullback_zpow,hpProd]
    simp only [H,hLeft,hRight,LineBundleClass.pullback_zpow,inv_zpow',neg_neg,mul_assoc]
  refine ⟨hCart,?_⟩
  change OriginalTotalTransformBasisInput k (β ≫ π) (n+r) H E
  unfold OriginalTotalTransformBasisInput
  refine ⟨hIntX,hProperX,hSmoothX,hProjX,?_,?_,?_,?_,?_,?_⟩
  · intro a
    obtain ⟨b,v,hb⟩ := hGenX a
    obtain ⟨d,u,hu⟩ := hGenY b
    refine ⟨d,Fin.addCases u v,?_⟩
    rw [hFactor]
    simp only [Fin.addCases_left,Fin.addCases_right,← hu]
    exact hb
  · exact (hPB H₀ H₀).trans hSelfY
  · intro i
    rcases hSplit i with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · rw [hLeft]
      exact (hPB H₀ (E₀ a)).trans (hCrossY a)
    · rw [hRight]
      exact hCross H₀ b
  · intro i
    rcases hSplit i with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · rw [hLeft]
      exact (hPB (E₀ a) (E₀ a)).trans (hDiagY a)
    · rw [hRight]
      exact hDiag b
  · intro i j hne
    rcases hSplit i with ⟨a,rfl⟩ | ⟨b,rfl⟩ <;>
      rcases hSplit j with ⟨a',rfl⟩ | ⟨b',rfl⟩
    · rw [hLeft,hLeft]
      exact (hPB (E₀ a) (E₀ a')).trans
        (hOtherY a a' (fun e => hne (congrArg (Fin.castAdd r) e)))
    · rw [hLeft,hRight]
      exact hCross (E₀ a) b'
    · rw [hRight,hLeft,classIntersectionNumber_comm]
      exact hCross (E₀ a') b
    · rw [hRight,hRight]
      exact hOther b b' (fun e => hne (congrArg (Fin.natAdd n) e))
  · intro d hd w L hL
    let B : LineBundleClass Y := H₀^d * ∏ i : Fin n, E₀ i ^ (-w (Fin.castAdd r i))
    obtain ⟨M,hM⟩ := LineBundleClass.mk_surjective B
    have hMClass : mk M = H₀^d * ∏ i : Fin n, E₀ i ^ (-w (Fin.castAdd r i)) := hM
    have hMTwo := hTwoY d hd (fun i => w (Fin.castAdd r i)) M hMClass
    obtain ⟨hCart',_hInt,_hProper,_hSmooth,_hProj,hTwo⟩ :=
      actual_original_ordinary_surface_all_signed_hTwo π hProjY m hp distinct M hMTwo
    have hCartEq : hCart' = hCart := Subsingleton.elim _ _
    subst hCart'
    have hClass : mk L = LineBundleClass.pullback β (mk M) *
        ∏ j : Fin r, A j ^ w (Fin.natAdd n j) := by
      rw [hMClass]
      exact hL.trans (hFactor d w)
    exact (hTwo (fun j => w (Fin.natAdd n j))).2 L hClass

theorem actual_original_finite_marked_tower_total_transforms
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    (T : OriginalMarkedPlaneTower k X π n) :
    ∃ (H : LineBundleClass X) (E : Fin n → LineBundleClass X),
      OriginalMarkedTotalTransformRoster k T H E ∧
        OriginalTotalTransformBasisInput k π n H E := by
  classical
  induction T with
  | base =>
    let P := originalPlane k
    let π₀ : P ⟶ Spec (.of k) := Proj.toSpecCoeff (grade k)
    let _ : P.Over (Spec (.of k)) := ⟨π₀⟩
    let H := originalPlaneHyperplaneClass k
    let E : Fin 0 → LineBundleClass P := fun i => Fin.elim0 i
    obtain ⟨hInt,hProper,hSmooth,hProj,hGen,hSelf,hTwo⟩ :=
      actual_original_plane_total_transform_base k
    refine ⟨H,E,OriginalMarkedTotalTransformRoster.base (k := k),?_⟩
    change OriginalTotalTransformBasisInput k π₀ 0 H E
    unfold OriginalTotalTransformBasisInput
    refine ⟨hInt,hProper,hSmooth,hProj,?_,hSelf,?_,?_,?_,?_⟩
    · intro a
      obtain ⟨d,hd⟩ := hGen a
      exact ⟨d,fun i => Fin.elim0 i,by simpa using hd⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro d hd w L hL
      exact hTwo d hd L (by simpa using hL)
  | @step Y π n r T m hp distinct ih =>
    obtain ⟨H₀,E₀,hRoster,hPrior⟩ := ih
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    obtain ⟨hCart,hNew⟩ :=
      actual_original_marked_stage_extend_total_transform_basis π H₀ E₀ hPrior m hp distinct
    refine ⟨LineBundleClass.pullback β H₀,
      Fin.addCases (fun i => LineBundleClass.pullback β (E₀ i))
        (fun j => (mk (hCart j).toInvertibleSheaf)⁻¹),?_ ,hNew⟩
    exact OriginalMarkedTotalTransformRoster.step hRoster hCart

end
end BiranII.JointOrdinary
