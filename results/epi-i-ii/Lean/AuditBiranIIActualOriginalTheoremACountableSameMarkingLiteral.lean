import BiranIIActualOriginalTheoremACountableSameMarking

/-! Independent raw simultaneous original finite gluing endpoint, with
critical intervals expanded and the common original blowup explicit. -/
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

theorem literal_actual_original_theorem_A_countable_same_marking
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
    (hc : ∀ d, tri (r d) ≤ jetLength (n d) ∧ jetLength (n d) < tri (r d+1))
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
            (Module.finrank k Γ(L,⊤) : ℤ) = max (χ d - (jetLength (n d) : ℤ)) 0 :=
  actual_original_theorem_A_countable_same_marking π hProj p hp D₀ h₂
    q hq n r hn hc hInner hOuter

end
end BiranII.JointOrdinary
