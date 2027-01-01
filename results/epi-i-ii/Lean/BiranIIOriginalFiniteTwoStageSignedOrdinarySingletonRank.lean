import BiranIIOriginalFiniteTwoStageOrdinarySingletonConvex
import BiranIINativeSignedMovingMarkedLineRank
import BiranIIOriginalFiniteTwoStageEulerGeometry

/-! The ordinary singleton for q = 14 with the other fixed signed orders at least −1. The separator, the principal open and the second marks determine the signed Γ transfer on the canonical first weighted line. -/
namespace BiranII.OriginalFiniteTwoStageSignedOrdinarySingletonRank
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalOrdinarySingletonOffCenter BiranII.OriginalOrdinarySingletonGlobalFrame
open BiranII.OriginalFiniteTwoStageOrdinarySingletonConvex
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.NativeSignedMovingMarkedLineRank
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Actual signed moving class result on a rigid base scheme. This keeps
the actual section-space operands rigid in the concrete original
principal-open theorem. -/
def SignedOrdinaryMovingClassData {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) {ρ : Type z} [Fintype ρ]
    (q : Option ρ → (Spec (CommRingCat.of k) ⟶ Y))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (nH : ρ → ℤ) (n : ℕ) : Prop :=
  let I : Y.IdealSheafData := ⨅ b, (q b).ker
  let X := I.blowup
  let β := I.blowupToBase
  let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
  let W (r : ℕ) : Option ρ → ℤ := fun b => b.elim (r : ℤ) nH
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
  ∃ (hCart : ∀ b, ((q b).ker.comap β).IsEffectiveCartier)
    (M : ℕ → InvertibleSheaf X),
    let C (r : ℕ) := LineBundleClass.pullback β (mk QB) *
      (∏ b, mk (hCart b).toInvertibleSheaf ^ W r b)
    (∀ r, mk (M r) = C r) ∧
    (∀ r, HasNativeCofinalFrames (M r).obj) ∧
    (∀ r, Module.Finite k Γ((M r).obj,⊤)) ∧
    (2 * Module.finrank k Γ((M (n+1)).obj,⊤) ≤
      Module.finrank k Γ((M n).obj,⊤) + Module.finrank k Γ((M (n+2)).obj,⊤) + 1) ∧
    ∀ (r : ℕ) (N : InvertibleSheaf X), mk N = C r →
      Nonempty (Γ(N.obj,⊤) ≃ₗ[k] Γ((M r).obj,⊤))

variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι]

theorem actual_original_finite_two_stage_signed_ordinary_singleton_rank
    (p : ι → k × k) (hp : Function.Injective p)
    {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let X₁ := (originalFiniteProjectiveCenter p).blowup
    let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
    let _ : X₁.Over (Spec (CommRingCat.of k)) := ⟨originalGlobalFirstGround p⟩
    ∃ a : k, (∀ j, a ≠ (p j).1) ∧
      ∃ hs : MvPolynomial.eval (markCoordinate (a,0)) (ordinarySingletonSeparator p) ≠ 0,
        ∃ v : Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶ X₁,
          IsOpenImmersion v ∧
          IsPullback (𝟙 (Spec (CommRingCat.of (ordinarySingletonRing p a)))) v
            (ordinarySingletonPlaneChart p a) β₁ ∧
          v ≫ β₁ = ordinarySingletonPlaneChart p a ∧
          ∀ (nV : ι → ℕ) (degree : ℤ) (nH : ρ → ℤ) (_hnH : ∀ b, -1 ≤ nH b) (n : ℕ),
            let L := originalFiniteProjectiveWeightedLine p nV degree
            ∃ hL : HasNativeCofinalFrames L,
              ∃ D : Polynomial k, D ≠ 0 ∧ (∃ t : k, D.eval t ≠ 0) ∧
                ∀ t : k, D.eval t ≠ 0 →
                  let m := originalOrdinarySingletonMark p a hs v t
                  let q' : Option ρ → (Spec (CommRingCat.of k) ⟶ X₁) := fun b => b.elim m q
                  m ≫ β₁ = originalPointX₀ a t ∧
                  (∀ b, q' b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k))) ∧
                  Function.Injective (fun b => q' b (⊥ : PrimeSpectrum k)) ∧
                  SignedOrdinaryMovingClassData (originalGlobalFirstGround p) q' L hL nH n := by
  intro X₁ β₁ over₁
  let π := originalGlobalFirstGround p
  let _ : X₁.Over (Spec (CommRingCat.of k)) := over₁
  let hGeom := actual_original_finite_first_geometry p hp
  let _ : IsProper π := hGeom.2.1
  let _ : SmoothOfRelativeDimension 2 π := hGeom.2.2
  let _ : IsSeparated π := inferInstance
  obtain ⟨a,ha,hs,v,hOpen,hPB,hv,hAll⟩ :=
    actual_original_finite_two_stage_ordinary_singleton_convex p hp q hq hDistinct
  refine ⟨a,ha,hs,v,hOpen,hPB,hv,?_⟩
  intro nV degree nH hnH n L
  have hL : HasNativeCofinalFrames L :=
    (actual_original_finite_projective_weighted_line_frames_and_finite p hp nV degree).1
  obtain ⟨D,hD,hEx,hR⟩ := hAll nV degree (fun b => (nH b).toNat) n
  refine ⟨hL,D,hD,hEx,?_⟩
  intro t ht
  obtain ⟨hMarked,hBaseAll,hDistinctAll,hFinite,hRank⟩ := hR t ht
  let m := originalOrdinarySingletonMark p a hs v t
  let q' : Option ρ → (Spec (CommRingCat.of k) ⟶ X₁) := fun b => b.elim m q
  let I₂ : X₁.IdealSheafData := ⨅ b, (q' b).ker
  let X₂ := I₂.blowup
  let β₂ := I₂.blowupToBase
  let _ : X₂.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ π⟩
  let W₀ (r : ℕ) : Option ρ → ℕ := fun b => b.elim r (fun j => (nH j).toNat)
  let K (r : ℕ) : X₁.IdealSheafData := ∏ b, (q' b).ker ^ W₀ r b
  let KOld (r : ℕ) : X₁.IdealSheafData := m.ker ^ r * ∏ b, (q b).ker ^ (nH b).toNat
  let L₂ (r : ℕ) := siteTensor ((Scheme.Modules.pullback β₂).obj L) ((K r).comap β₂).sheaf
  let LOld (r : ℕ) := siteTensor ((Scheme.Modules.pullback β₂).obj L) ((KOld r).comap β₂).sheaf
  have hK (r : ℕ) : K r = KOld r :=
    Fintype.prod_option (fun b : Option ρ => (q' b).ker ^ W₀ r b)
  have hL₀ (r : ℕ) : L₂ r = LOld r :=
    congrArg (fun J : X₁.IdealSheafData => siteTensor ((Scheme.Modules.pullback β₂).obj L)
      (J.comap β₂).sheaf) (hK r)
  have hFin₀ (r : ℕ) : Module.Finite k Γ(L₂ r,⊤) :=
    Eq.mp (congrArg (fun N : X₂.Modules => Module.Finite k Γ(N,⊤)) (hL₀ r).symm) (hFinite r)
  have hDim (r : ℕ) : Module.finrank k Γ(L₂ r,⊤) = Module.finrank k Γ(LOld r,⊤) :=
    congrArg (fun N : X₂.Modules => Module.finrank k Γ(N,⊤)) (hL₀ r)
  have hRank₀ : 2 * Module.finrank k Γ(L₂ (n+1),⊤) ≤
      Module.finrank k Γ(L₂ n,⊤) + Module.finrank k Γ(L₂ (n+2),⊤) + 1 := by
    rw [hDim (n+1),hDim n,hDim (n+2)]
    exact hRank
  refine ⟨hMarked,hBaseAll,hDistinctAll,?_⟩
  exact actual_native_signed_moving_marked_line_rank π q' hBaseAll hDistinctAll L hL nH hnH
    n hFin₀ hRank₀

end
end BiranII.OriginalFiniteTwoStageSignedOrdinarySingletonRank
