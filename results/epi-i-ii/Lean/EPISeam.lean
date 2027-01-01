import BiranIIJointSimultaneousGluing
import EPIThickeningCentralDivisor
import BiranIIJointOrdinaryBounds

namespace EPI.I_II.Explicit
open BiranII BiranII.JointGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalPhysicalSelectedFamilyGenericInterpolationUpper
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Y : Scheme.{u}} [IsIntegral Y]
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Marks : ι → Type u}
variable [Finite (Σ i, Marks i)] [DecidableEq (Σ i, Marks i)]

open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeSelectedMarkedDirectionCorner BiranII.OriginalSurfaceAffineLabel
open LinearMap Module

open BiranII BiranII.NativeMatrixMovedJetRows BiranII.NativeMatrixMovedMatchingBlock
open BiranII.NativeMatrixMovedTraceInvariants BiranII.NativeMatrixMovedMatchingMinimum
open BiranII.NativeMatrixMovedMatchingRankOpen BiranII.NativeProjectiveMatrixMatching
open BiranII.NativeProjectiveMatchingBigChart BiranII.NativeSelectedMarkedDirectionCorner
open BiranII.NativeTopJetTraceDefects Module LinearMap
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

/-- II.3.1. The same maximum gives the generic matching dimension and
bounds the ordered moving-point system. The formula for the minimum holds
for every system of binary restrictions with the indicated joint kernels.
An actual realization of those kernel dimensions is supplied as well. -/
theorem partII_simultaneous
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (P₀ : ∀ i, Marks i → k × k) (hP₀ : ∀ i, Function.Injective (P₀ i))
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ) (nV : ι → ℕ)
    (D₀ : Y.Modules)
    (line : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (_root_.SheafOfModules.unit (Y.ringCatSheaf.over U) ≅ D₀.over U))
    (hFinite : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Module.Finite k Γ(D₀,⊤)) :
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
    ∃ u : ℤ, maximumAt (corner H c₀) u ∧
      let bnd := u + ∑ i, (β₀ i : ℤ)
      maximumAt (defects H a (fun i => β₀ i) (fun i => γ₀ i)) bnd ∧
      (∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
          (r : ∀ i, V →ₗ[k] Layer k (nV i)), ∀ T, outerCount r T = H T) ∧
      (∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
          (r : ∀ i, V →ₗ[k] Layer k (nV i)), (∀ T, outerCount r T = H T) →
        let NN (i : ι) (a : FOwn i) := hWeight i a.val
        let PP (i : ι) (a : FOwn i) := P₀ i a.val
        let M := matrixMovedSeamDim nV NN PP r
        ∃ (x₀ : ProjectiveMotionVariable ι → k) (Δ : ProjectiveMotionRing k ι),
          MvPolynomial.eval x₀ Δ ≠ 0 ∧
          Dense (PrimeSpectrum.basicOpen Δ : Set (PrimeSpectrum (ProjectiveMotionRing k ι))) ∧
          (∀ q, bnd ≤ (M q : ℤ)) ∧
          (∀ x, MvPolynomial.eval x Δ ≠ 0 →
            originalMotionBigCell (normalizedMotionMatrix x) ∧
            (M (normalizedMotionMatrix x) : ℤ) = bnd)) ∧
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
              (Module.finrank F Γ(L,⊤) : ℤ)) := by
  classical
  choose U hu e using line
  let atlas := TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofForallMem Y
    (M := D₀) U hu (fun y => (e y).some)
  let D : TauCeti.AlgebraicGeometry.InvertibleSheaf Y := ⟨D₀,atlas.isInvertible⟩
  have hD₀ : HasNativeCofinalFrames D₀ := EPI.ExtRow.Thickening.frames_line D
  intro ovY fm fM FOwn hWeight H β γ c a
  obtain ⟨u,hu,hmax,hOrd⟩ :=
    original_surface_interpolation π p hbase distinct P₀ hP₀ sH nH nV D₀ hD₀ hFinite
  refine ⟨u,best_iff.mp hu,hmax,?_,?_,hOrd⟩
  · obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEt,hKer,⟨_⟩⟩ :=
      framed_charts π p hbase D₀ hD₀ distinct
    let _ : ∀ i, Algebra k (A i) := alg
    let _ : ∀ i, IsOpenImmersion (v i) := hOpen
    let _ : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)) := hEt
    let I := ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker
    obtain ⟨_,_,_,_,_,fd,he,_⟩ :=
      geometric_minimum_of_corner π p hbase (fun i => A i) v hv I rfl avoid owns
        inferInstance coord hKer D₀ nV FOwn hWeight P₀ hP₀ hD₀ hFinite u hu
    exact ⟨_,_,_,fd,_,he⟩
  · intro V ag mv hv r h
    exact dense_minimum_of_original_corner FOwn hWeight P₀ nV _ u r h hu

end
end EPI.I_II.Explicit
