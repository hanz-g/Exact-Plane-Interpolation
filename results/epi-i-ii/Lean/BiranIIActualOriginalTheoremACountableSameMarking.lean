import BiranIIActualOriginalTheoremASameBaseDenseOpen
import EPINativeOrderedCountableConfiguration
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-! Remark 3.4: countably many instances of the original Theorem A
on the same original surface and finite roster, one actual rational
ordered configuration, one official blowup, and all actual direct
weighted line-bundle dimensions simultaneously. -/
namespace BiranII.JointOrdinary
open TopologicalSpace
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open BiranII.JointGluing BiranII.OriginalInnerCriticalRanks
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeOrderedCartesianMarkedSections
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_theorem_A_countable_same_marking
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Uncountable k]
    {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type u} [Fintype ι]
    {δ : Type v} [Countable δ] [Nonempty δ]
    (p : δ → (Spec (.of k) ⟶ Y)) (hp : ∀ d, p d ≫ π = 𝟙 _)
    (D₀ : δ → InvertibleSheaf Y) (h₂ : ∀ d, Subsingleton (Cohomology (D₀ d).obj 2))
    (q : δ → ι → k × k) (hq : ∀ d, Function.Injective (q d))
    (n : δ → ι → ℕ) (r : δ → ℕ) (hn : ∀ d, ∃ i, 0 < n d i)
    (hc : ∀ d, critical (jetLength (n d)) (r d))
    (hInner : ∀ d,
      let Yᵢ := (originalFiniteProjectiveCenter (q d)).blowup
      let _ : Yᵢ.Over (Spec (.of k)) := ⟨originalGlobalFirstGround (q d)⟩
      Module.finrank k Γ(originalFiniteProjectiveWeightedLine (q d) (n d)
        (((r d) : ℤ)-1),⊤) = 0 ∧
      (tri (r d) < jetLength (n d) →
        Module.finrank k (Cohomology
          (originalFiniteProjectiveWeightedLine (q d) (n d) (r d : ℤ)) 1) = 0))
    (hOuter : ∀ d,
      let C : Type u := ULift.{u} Unit
      let I : Y.IdealSheafData := ⨅ _ : C, (p d).ker
      let β := I.blowupToBase
      let _ : Y.Over (Spec (.of k)) := ⟨π⟩
      let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
      let χ : ℤ := (Module.finrank k (Cohomology (D₀ d).obj 0) : ℤ) -
        (Module.finrank k (Cohomology (D₀ d).obj 1) : ℤ)
      let out (j : ℕ) : ℤ := Module.finrank k Γ(siteTensor
        ((Scheme.Modules.pullback β).obj (D₀ d).obj) (((p d).ker^j).comap β).sheaf,⊤)
      out (r d) = max (χ-tri (r d)) 0 ∧
      (tri (r d) < jetLength (n d) →
        out (r d+1) = max (χ-tri (r d+1)) 0)) :
    let C : Type u := ULift.{u} Unit
    let s : Finset (Σ _ : C, ι) := Finset.univ
    let N := Fintype.card s
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let χ (d : δ) : ℤ := (Module.finrank k (Cohomology (D₀ d).obj 0) : ℤ) -
      (Module.finrank k (Cohomology (D₀ d).obj 1) : ℤ)
    ∀ (W : (orderedPower π N).Opens), W ≠ ⊥ →
      ∃ t : Spec (.of k) ⟶ orderedPower π N,
        t ≫ orderedGround π N = 𝟙 _ ∧
        t (IsLocalRing.closedPoint k) ∈ W ∧
        t (IsLocalRing.closedPoint k) ∈ orderedDistinctOpen π N ∧
        let m (a : s) := t ≫ orderedProjection π N (Fintype.equivFin s a)
        (∀ a : s, m a ≫ π = 𝟙 _) ∧ Function.Injective m ∧
        let J : Y.IdealSheafData := ⨅ a : s, (m a).ker
        let b := J.blowupToBase
        let _ : J.blowup.Over (Spec (.of k)) := ⟨b ≫ π⟩
        ∀ d : δ,
          let K : Y.IdealSheafData := ∏ a : s, (m a).ker ^ n d a.val.2
          let L := siteTensor ((Scheme.Modules.pullback b).obj (D₀ d).obj) (K.comap b).sheaf
          Module.Finite k Γ(L,⊤) ∧
            (Module.finrank k Γ(L,⊤) : ℤ) = max (χ d - (jetLength (n d) : ℤ)) 0 := by
  classical
  intro C s N ovY χ W hW
  let : Y.Over (Spec (.of k)) := ovY
  let d₀ : δ := Classical.choice inferInstance
  let : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  let : GeometricallyIntegral π :=
    TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section
      (s := p d₀) (hp d₀)
  have hOne (d : δ) :
      ∃ G : (orderedPower π N).Opens,
        Dense (G : Set (orderedPower π N)) ∧ orderedDistinctOpen π N ≠ ⊥ ∧
        ∀ (t : Spec (.of k) ⟶ orderedPower π N)
          (_ht : t ≫ orderedGround π N = 𝟙 _)
          (x : Spec (.of k)), t x ∈ G → t x ∈ orderedDistinctOpen π N →
          let m (a : s) := t ≫ orderedProjection π N (Fintype.equivFin s a)
          let J : Y.IdealSheafData := ⨅ a : s, (m a).ker
          let K : Y.IdealSheafData := ∏ a : s, (m a).ker ^ n d a.val.2
          let b := J.blowupToBase
          let _ : J.blowup.Over (Spec (.of k)) := ⟨b ≫ π⟩
          let L := siteTensor ((Scheme.Modules.pullback b).obj (D₀ d).obj) (K.comap b).sheaf
          Module.Finite k Γ(L,⊤) ∧
            (Module.finrank k Γ(L,⊤) : ℤ) = max (χ d - (jetLength (n d) : ℤ)) 0 :=
    actual_original_theorem_A_same_base_dense_open π hProj (p d) (hp d)
      (D₀ d) (h₂ d) (q d) (hq d) (n d) (r d) (hn d) (hc d) (hInner d)
      (hOuter d).1 (hOuter d).2
  choose G hDense hDistinct hRead using hOne
  have hG (d : δ) : G d ≠ ⊥ := by
    obtain ⟨x,_⟩ := (Opens.ne_bot_iff_nonempty _).mp (hDistinct d)
    intro he
    have hh : x ∈ closure (G d : Set (orderedPower π N)) := hDense d x
    rw [he,Opens.coe_bot,closure_empty] at hh
    exact hh
  obtain ⟨t,ht,hground,hd,hinj,hWt,hAll⟩ :=
    EPI.NativeOrderedCountableConfiguration.actual_ordered_configuration_countable_simultaneous
      k π N (hDistinct d₀) W hW G hG
  refine ⟨t,ht,hWt,hd,fun a => hground (Fintype.equivFin s a),
    hinj.comp (Fintype.equivFin s).injective,?_⟩
  intro J b ovZ d K L
  let : J.blowup.Over (Spec (.of k)) := ovZ
  let x : ↥(Spec (.of k)) := IsLocalRing.closedPoint k
  exact hRead d t ht x (hAll d) hd

end
end BiranII.JointOrdinary
