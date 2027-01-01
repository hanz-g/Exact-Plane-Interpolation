import BiranIIActualOriginalTheoremAFiniteGluing

/-! Independent raw original native hypotheses and conclusion, with the
critical interval expanded and the actual official ordinary blowup
written out. -/
namespace BiranII.JointOrdinary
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
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem literal_actual_original_theorem_A_finite_gluing
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    (p : Spec (.of k) ⟶ Y) (hp : p ≫ π = 𝟙 (Spec (.of k)))
    (D₀ : InvertibleSheaf Y) (h₂ : Subsingleton (Cohomology D₀.obj 2))
    {ι : Type u} [Fintype ι] (q : ι → k × k) (hq : Function.Injective q)
    (n : ι → ℕ) (r : ℕ) (hn : ∃ i, 0 < n i)
    (hc : tri r ≤ jetLength n ∧ jetLength n < tri (r+1))
    (hInner :
      let Yᵢ := (originalFiniteProjectiveCenter q).blowup
      let _ : Yᵢ.Over (Spec (.of k)) := ⟨originalGlobalFirstGround q⟩
      Module.finrank k Γ(originalFiniteProjectiveWeightedLine q n ((r : ℤ)-1),⊤) = 0 ∧
      (tri r < jetLength n →
        Module.finrank k (Cohomology (originalFiniteProjectiveWeightedLine q n (r : ℤ)) 1) = 0)) :
    let C : Type u := ULift.{u} Unit
    let I : Y.IdealSheafData := ⨅ _ : C, p.ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let χ : ℤ := (Module.finrank k (Cohomology D₀.obj 0) : ℤ) -
      (Module.finrank k (Cohomology D₀.obj 1) : ℤ)
    let out (j : ℕ) : ℤ := Module.finrank k Γ(siteTensor ((Scheme.Modules.pullback β).obj D₀.obj)
      ((p.ker^j).comap β).sheaf,⊤)
    out r = max (χ-tri r) 0 →
    (tri r < jetLength n → out (r+1) = max (χ-tri (r+1)) 0) →
    let s : Finset (Σ _ : C, ι) := Finset.univ
    let w (b : s) := n b.val.2
    let N := Fintype.card s
    ∃ e : s ≃ ι, (∀ b, e b = b.val.2) ∧ N = Fintype.card ι ∧
      ∃ G : (orderedPower π N).Opens,
        Dense (G : Set (orderedPower π N)) ∧
        Dense ((orderedDistinctOpen π N).ι ⁻¹' (G : Set (orderedPower π N))) ∧
        (∃ t₀ : Spec (.of (FractionRing (PowerSeries k))) ⟶ orderedPower π N,
          t₀ ≫ orderedGround π N =
            Spec.map (CommRingCat.ofHom (algebraMap k (FractionRing (PowerSeries k)))) ∧
          ∀ x : Spec (.of (FractionRing (PowerSeries k))), t₀ x ∈ G ∧ t₀ x ∈ orderedDistinctOpen π N) ∧
        ∀ (F : Type u) [Field F] [Algebra k F] {Y₁ : Scheme.{u}} [Y₁.Over (Spec (.of F))]
          (g : Y₁ ⟶ Y) (H : IsPullback g (Y₁ ↘ Spec (.of F)) π
            (Spec.map (CommRingCat.ofHom (algebraMap k F))))
          (t : Spec (.of F) ⟶ orderedPower π N)
          (ht : t ≫ orderedGround π N = Spec.map (CommRingCat.ofHom (algebraMap k F)))
          (x : Spec (.of F)), t x ∈ G → t x ∈ orderedDistinctOpen π N →
          let m (a : s) : Spec (.of F) ⟶ Y₁ :=
            configurationMark (k := k) (F := F) (X := Y) (Y := Y₁) (I := s) g H t ht a
          let Q := (Scheme.Modules.pullback g).obj D₀.obj
          let K : Y₁.IdealSheafData := ∏ a : s, (m a).ker ^ w a
          let J : Y₁.IdealSheafData := ⨅ a : s, (m a).ker
          let b := J.blowupToBase
          let _ : J.blowup.Over (Spec (.of F)) := ⟨b ≫ (Y₁ ↘ Spec (.of F))⟩
          let L := siteTensor ((Scheme.Modules.pullback b).obj Q) (K.comap b).sheaf
          Module.Finite F Γ(L,⊤) ∧
            (Module.finrank F Γ(L,⊤) : ℤ) = max (χ - (jetLength n : ℤ)) 0 :=
  actual_original_theorem_A_finite_gluing π hProj p hp D₀ h₂ q hq n r hn hc hInner

end
end BiranII.JointOrdinary
