import BiranIIJointGeometricMinimum
import BiranIIJointOrdinaryBounds
import BiranIIJointOriginalSurfaceInterpolation

/-! Paper II, simultaneous gluing. The same integer is both the minimum
    on the projective matrix chart for the actual old restriction maps
    and the upper bound on the genuine ordinary strict transforms at
    the new points. Both displayed maxima use the original, unmoved data.
    The first choice of étale charts is shared by the two constructions. -/
namespace BiranII.JointGluing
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

def simultaneousGluingResult
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (P₀ : ∀ i, Marks i → k × k)
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ) (nV : ι → ℕ)
    (D₀ : Y.Modules) : Prop :=
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (CommRingCat.of k)) :=
      inferInstanceAs (SmoothOfRelativeDimension 2 π)
    let _ : IsProper (Y ↘ Spec (CommRingCat.of k)) := inferInstanceAs (IsProper π)
    let _ : ∀ i, Finite (Marks i) := fun i =>
      Finite.of_injective (fun mm => (⟨i,mm⟩ : Σ j, Marks j)) (by
        intro a b h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    let _ : ∀ i, Fintype (Marks i) := fun i => Fintype.ofFinite (Marks i)
    let FOwn : ∀ i, Finset (Marks i) := fun i => Finset.univ.filter
      (fun mm => (⟨i,mm⟩ : Σ j, Marks j) ∈ sH)
    let hWeight (i : ι) : Marks i → ℕ := fun mm => nH ⟨i,mm⟩
    let H := outerOnY π p D₀ nV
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
      (∃ (A : ι → CommRingCat.{u}) (alg : ∀ i, Algebra k (A i)),
        let _ : ∀ i, Algebra k (A i) := alg
        ∃ (v : ∀ i, Spec (A i) ⟶ Y)
          (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
          (hOpen : ∀ i, IsOpenImmersion (v i)) (hp : ∀ i, Set.range (p i) ⊆ Set.range (v i)),
          let _ : ∀ i, IsOpenImmersion (v i) := hOpen
          ∃ (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
            (avoid : ∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
            (_hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)))
            (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
              (v := v i) (p := p i) (hp := hp i) (π := π) (hv := hv i) (hpk := hbase i)).toRingHom =
              Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j))),
            let I := ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker
            fixedOuterMinimum π p hbase (fun i => A i) v hv I rfl avoid hp
              coord hKer D₀ nV FOwn hWeight P₀ bnd) ∧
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
          ordinaryBoundsAt (k := k) (F := F) g H t ht x _hDist w' D₀ bnd

theorem original_surface_simultaneous_gluing
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (P₀ : ∀ i, Marks i → k × k) (hP₀ : ∀ i, Function.Injective (P₀ i))
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ) (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (hFinite : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩; Module.Finite k Γ(D₀,⊤)) :
    simultaneousGluingResult π p hbase P₀ sH nH nV D₀ := by
  classical
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEt,hKer,⟨e⟩⟩ :=
    framed_charts π p hbase D₀ hD₀ distinct
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  let _ : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)) := hEt
  let I := ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker
  have hJoint :=
    joint_of_actual_upper π p hbase (fun i => A i) v hv I rfl avoid owns
      inferInstance coord hKer P₀ hP₀ sH nH nV D₀ hD₀ hFinite e
      (actual_original_physical_selected_family_generic_interpolation_upper
        π p hbase (fun i => A i) v hv I rfl avoid owns
        inferInstance coord hKer P₀ hP₀ sH nH nV D₀ hD₀ hFinite)
  obtain ⟨u,hu,hmax,G,hG,hGD,ht₀,hAll⟩ := hJoint
  unfold simultaneousGluingResult
  intro overY smoothY properY fm fM FOwn n H β γ c a
  refine ⟨u,best_iff.mp hu,hmax,?_,G,hG,hGD,ht₀,?_⟩
  · exact ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEt,hKer,
      geometric_minimum_of_corner π p hbase (fun i => A i) v hv I rfl avoid owns
        inferInstance coord hKer D₀ nV FOwn n P₀ hP₀ hD₀ hFinite u hu⟩
  · intro F instF instAlg Y₁ instOver g h t ht x hmem hdist
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (CommRingCat.of k)) :=
      inferInstanceAs (SmoothOfRelativeDimension 2 π)
    let _ : IsProper (Y ↘ Spec (CommRingCat.of k)) := inferInstanceAs (IsProper π)
    exact ordinary_bounds_at_of_ground (k := k) (F := F)
      g h t ht x hdist (fun a : sH => nH a.val) D₀ _ hD₀ (hAll F g h t ht x hmem hdist)

end
end BiranII.JointGluing
