import BiranIIActualOriginalSingleCenterDenseBaseExact
import BiranIIActualOriginalInnerCriticalRanks
import BiranIIActualOriginalOrdinarySurfaceMarkedHTwoEuler
import BiranIIActualOriginalOneCenterWeightedHZeroReadback
import BiranIIActualNativeOrderedConfigurationOfficialWeightedSections

/-! Paper II, Theorem A. On the given smooth integral projective surface Y, the actual
inner-plane cohomology conditions and the two actual outer adjacent h^0 conditions on the blowup
at the given p imply exact h^0 on the actual ordinary blowup at general marks of Y. When the
inner length is triangular, both the upper inner condition and the extra upper outer condition
are omitted. The singleton tag preserves all original labels. The existing native joint
degeneration constructs the dense configuration open; the ordinary direct-image comparison
identifies the final line on the literal official blowup. -/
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

theorem actual_original_theorem_A_finite_gluing
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    (p : Spec (.of k) ⟶ Y) (hp : p ≫ π = 𝟙 (Spec (.of k)))
    (D₀ : InvertibleSheaf Y) (h₂ : Subsingleton (Cohomology D₀.obj 2))
    {ι : Type u} [Fintype ι] (q : ι → k × k) (hq : Function.Injective q)
    (n : ι → ℕ) (r : ℕ) (hn : ∃ i, 0 < n i)
    (hc : critical (jetLength n) r)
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
            (Module.finrank F Γ(L,⊤) : ℤ) = max (χ - (jetLength n : ℤ)) 0 := by
  classical
  intro C I β ovY ovX χ out hOuter hOuter' s w N
  let _ : Y.Over (Spec (.of k)) := ovY
  let _ : I.blowup.Over (Spec (.of k)) := ovX
  let _ : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper π)
  let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 2 π)
  let m₀ : C → (Spec (.of k) ⟶ Y) := fun _ => p
  have hDistinct : Function.Injective (fun i : C => m₀ i (⊥ : PrimeSpectrum k)) :=
    fun i j _ => Subsingleton.elim i j
  have hFinite : Module.Finite k Γ(D₀.obj,⊤) :=
    (actual_original_ordinary_surface_marked_hTwo_euler π hProj m₀
      (fun _ => hp) hDistinct D₀ h₂).1
  have hIn := actual_original_inner_critical_ranks q hq n r hn hc hInner.1 hInner.2
  have hOutRead := actual_original_one_center_weighted_hZero_readback π p hp D₀
  have hOut (j : ℕ) : out j =
      (Module.finrank k Γ(siteTensor D₀.obj (p.ker^j).sheaf,⊤) : ℤ) := by
    have hNat : Module.finrank k Γ(siteTensor ((Scheme.Modules.pullback β).obj D₀.obj)
        ((p.ker^j).comap β).sheaf,⊤) =
          Module.finrank k Γ(siteTensor D₀.obj (p.ker^j).sheaf,⊤) := hOutRead.2 j
    change (Module.finrank k Γ(siteTensor ((Scheme.Modules.pullback β).obj D₀.obj)
      ((p.ker^j).comap β).sheaf,⊤) : ℤ) =
        (Module.finrank k Γ(siteTensor D₀.obj (p.ker^j).sheaf,⊤) : ℤ)
    exact congrArg (fun z : ℕ => (z : ℤ)) hNat
  have hDense := actual_original_single_center_dense_base_exact π p hp D₀ h₂ hFinite
    q hq n r hc hIn.1 hIn.2.1 ((hOut r).symm.trans hOuter)
      (fun h => (hOut (r+1)).symm.trans (hOuter' h))
  obtain ⟨e,he,hN,G,hG,hGD,ht₀,hAll⟩ := hDense
  refine ⟨e,he,hN,G,hG,hGD,ht₀,?_⟩
  intro F instField instAlg Y₁ ovY₁ g H t ht x hGx hd m Q K J b ovZ L
  let _ : Y₁.Over (Spec (.of F)) := ovY₁
  let _ : J.blowup.Over (Spec (.of F)) := ovZ
  have hBase := hAll F g H t ht x hGx hd
  have hBFin : Module.Finite F Γ(siteTensor Q K.sheaf,⊤) := hBase.1
  have hB : (Module.finrank F Γ(siteTensor Q K.sheaf,⊤) : ℤ) =
      max (χ - (jetLength n : ℤ)) 0 := hBase.2
  have hOrd := actual_native_ordered_configuration_official_weighted_sections
    (k := k) (F := F) (X := Y) (Y := Y₁) (ι := s) g H t ht x hd w D₀
  have hEq : Module.finrank F Γ(L,⊤) = Module.finrank F Γ(siteTensor Q K.sheaf,⊤) := hOrd.2.1
  have hEqZ : (Module.finrank F Γ(L,⊤) : ℤ) =
      (Module.finrank F Γ(siteTensor Q K.sheaf,⊤) : ℤ) := congrArg (fun z : ℕ => (z : ℤ)) hEq
  exact ⟨hOrd.2.2 hBFin,hEqZ.trans hB⟩

end
end BiranII.JointOrdinary
