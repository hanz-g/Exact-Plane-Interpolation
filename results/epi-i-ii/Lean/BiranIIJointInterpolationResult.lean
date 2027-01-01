import BiranIIJointSignedDefects
import BiranIIJointOuterDimensions
import BiranIIJointConfigurationBounds
import BiranIIOriginalPhysicalSelectedFamilyGenericInterpolationUpperStatement

/-! Paper II (3.1). A single value for the central dimension, the original
    signed maximum and the bound on a dense open of the ordered configuration
    space. All local numbers use the original weights and the very same points.
    Both ground and extension-field dimensions are taken over their own fields. -/
namespace BiranII.JointGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type u} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))


variable {Marks : ι → Type u}
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalNativeTauTensorForward
open BiranII.OriginalPhysicalSelectedFamilyGenericInterpolationUpperStatement
open BiranII.NativeSelectedMarkedDirectionCorner BiranII.NativeCentralMultiSeam
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeMarkedSectionsConfigurationPoint BiranII.NativeOrderedCartesianMarkedSections
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection TauCeti.AlgebraicGeometry.Scheme.Modules
open LinearMap Module
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxRecDepth 4096

def originalInterpolationResult [IsSeparated π]
    [Finite (Σ i, Marks i)] [Fintype ι] [DecidableEq ι] [DecidableEq (Σ i, Marks i)]
    (P₀ : ∀ i, Marks i → k × k)
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ) (nV : ι → ℕ)
    (D₀ : Y.Modules) : Prop :=
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : ∀ i, Finite (Marks i) := fun i =>
      Finite.of_injective (fun mm => (⟨i,mm⟩ : Σ j, Marks j)) (by
        intro a b h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    let _ : ∀ i, Fintype (Marks i) := fun i => Fintype.ofFinite (Marks i)
    let FOwn : ∀ i, Finset (Marks i) := fun i => Finset.univ.filter
      (fun mm => (⟨i,mm⟩ : Σ j, Marks j) ∈ sH)
    let hWeight (i : ι) : Marks i → ℕ := fun mm => nH ⟨i,mm⟩
    let H (T : Finset ι) : ℤ :=
      let J : Y.IdealSheafData := ∏ b ∈ (Finset.univ : Finset ι), (p b).ker ^
        (nV b + if b ∈ T then 1 else 0)
      (Module.finrank k Γ(siteTensor D₀ J.sheaf,⊤) : ℤ)
    let β₀ (i : ι) : ℕ := Module.finrank k (LinearMap.ker
      (atSites (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => P₀ i a.val) (nV i)))
    let γ₀ (i : ι) : ℕ := Module.finrank k (Targets k (fun a : FOwn i => hWeight i a.val) ⧸
      LinearMap.range (atSites (fun a : FOwn i => hWeight i a.val)
        (fun a : FOwn i => P₀ i a.val) (nV i+1)))
    let c₀ (i : ι) : ℤ := (codim (range (selectedMovedTrace FOwn hWeight P₀ nV i)) : ℤ)
    let a (i : ι) : ℤ := (jetLength (fun r : FOwn i => hWeight i r.val) : ℤ) - tri (nV i)
    ∃ u : ℤ, bestCorner H c₀ Finset.univ ∅ u ∧
      let bnd := u + ∑ i, (β₀ i : ℤ)
      maximumAt (defects H a (fun i => β₀ i) (fun i => γ₀ i)) bnd ∧
      let n := Fintype.card sH
      let w' : sH → ℕ := fun a => nH a.val
      ∃ G : (orderedPower π n).Opens,
        Dense (G : Set (orderedPower π n)) ∧
        Dense ((orderedDistinctOpen π n).ι ⁻¹' (G : Set (orderedPower π n))) ∧
        (∃ t₀ : Spec (CommRingCat.of (FractionRing (PowerSeries k))) ⟶ orderedPower π n,
          t₀ ≫ orderedGround π n = Spec.map (CommRingCat.ofHom (algebraMap k (FractionRing (PowerSeries k)))) ∧
          ∀ x : Spec (CommRingCat.of (FractionRing (PowerSeries k))), t₀ x ∈ G ∧ t₀ x ∈ orderedDistinctOpen π n) ∧
        ∀ (F : Type u) [Field F] [Algebra k F] {Y₁ : Scheme.{u}} [Y₁.Over (Spec (CommRingCat.of F))]
          (g : Y₁ ⟶ Y) (H : IsPullback g (Y₁ ↘ Spec (CommRingCat.of F)) π
            (Spec.map (CommRingCat.ofHom (algebraMap k F))))
          (t : Spec (CommRingCat.of F) ⟶ orderedPower π n)
          (ht : t ≫ orderedGround π n = Spec.map (CommRingCat.ofHom (algebraMap k F)))
          (x : Spec (CommRingCat.of F)) (_hG : t x ∈ G) (_hDist : t x ∈ orderedDistinctOpen π n),
          let m (a : sH) := configurationMark (k := k) (F := F) g H t ht a
          let Q := (Scheme.Modules.pullback g).obj D₀
          let K : Y₁.IdealSheafData := ∏ a ∈ (Finset.univ : Finset sH), ((m a).ker) ^ w' a
          let L := siteTensor Q K.sheaf
          Module.Finite F Γ(L,⊤) ∧
          (Module.finrank F Γ(L,⊤) : ℤ) ≤ bnd ∧
          max ((Module.finrank k Γ(D₀,⊤) : ℤ) - (jetLength w' : ℤ)) 0 ≤
            (Module.finrank F Γ(L,⊤) : ℤ) ∧
          (Subsingleton (Cohomology D₀ 2) →
            max ((Module.finrank k (Cohomology D₀ 0) : ℤ) -
              (Module.finrank k (Cohomology D₀ 1) : ℤ) +
              (Module.finrank k (Cohomology D₀ 2) : ℤ) - (jetLength w' : ℤ)) 0 ≤
              (Module.finrank F Γ(L,⊤) : ℤ))

theorem joint_of_actual_upper [IsAlgClosed k] [SmoothOfRelativeDimension 2 π]
    [Finite (Σ i, Marks i)] [IsSeparated π] [IsIntegral Y] [CharZero k] [Fintype ι] [DecidableEq ι] [DecidableEq (Σ i, Marks i)]
    (hY : IsProper π)
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    [hCoord : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))]
    (P₀ : ∀ i, Marks i → k × k) (hP₀ : ∀ i, Function.Injective (P₀ i))
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ) (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (hFinite : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩; Module.Finite k Γ(D₀,⊤))
    (e : ∀ i, SheafOfModules.unit (v i).opensRange.toScheme.ringCatSheaf ≅
      D₀.restrict (v i).opensRange.ι)
    (hActual : actual_original_physical_selected_family_generic_interpolation_upper_statement
      (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      hY coord hKer P₀ hP₀ sH nH nV D₀ hD₀ hFinite) :
    originalInterpolationResult π p P₀ sH nH nV D₀ := by
  classical
  unfold originalInterpolationResult
  intro overY hFm fM FOwn hWeight H β γ c a
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : Module.Finite k Γ(D₀,⊤) := hFinite
  let _ : IsProper (Y ↘ Spec (CommRingCat.of k)) := hY
  let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (CommRingCat.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 2 π)
  obtain ⟨Tη,eT,rη,gη,mη,hr,hg,hm,mq,hd,Zk,rZ,Mcentral,Isel,Jsel,Bsel,rB,Mlocal,
    _hNumbers,_hFin,u,hBest,_hCentral,hBound⟩ := hActual
  have hOuter := outer_dimensions_ground (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    hY coord hKer nV D₀ hD₀
  have hb : bestCorner H c Finset.univ ∅ u := by
    rw [← (show _ = H from funext hOuter)]
    exact hBest
  refine ⟨u,hb,?_⟩
  refine ⟨maximum_of_original_signed_defects FOwn hWeight P₀ nV H u hb, ?_⟩
  let Kη := FractionRing (PowerSeries k)
  let _ : Tη.Over (Spec (CommRingCat.of Kη)) := ⟨rη⟩
  obtain ⟨G,hG,hGD,⟨t₀,ht₀,_,hin⟩,hAll⟩ :=
    configuration_bounds_of_generic_witness (k := k) (F₀ := Kη)
      gη eT hr hg D₀ hD₀ sH A v hv coord e mη hm mq hd nH (u + ∑ i, (β i : ℤ)) hBound
  exact ⟨G,hG,hGD,⟨t₀,ht₀,hin⟩,hAll⟩

end
end BiranII.JointGluing
