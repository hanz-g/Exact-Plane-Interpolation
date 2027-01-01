import BiranIIActualOriginalNativeTheoremThreeOne

namespace BiranII.NativeOriginalSimultaneousGluing.Literal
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

open JointGluing JointOrdinary NativeOriginalFixedOuterMatching NativeOriginalOrdinaryInnerRealization
open NativeOriginalInnerSignedCost NativeOriginalSimultaneousDenseMatching
open OriginalOrdinaryPlaneAttachingDefects
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport
open NativeCofinalLineOfficialInvertible NativeOrderedCartesianMarkedSections
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

open NativeOriginalSimultaneousGluing

theorem literal_actual_original_theorem_three_one_full_printed_native_scope
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (P₀ : ∀ i, Marks i → k × k) (hP₀ : ∀ i, Function.Injective (P₀ i))
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ) (nV : ι → ℕ)
    (D₀ : InvertibleSheaf Y) :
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
    let T (i : ι) := jetLength (fun a : FOwn i => hWeight i a.val)
    let total := ∑ i, T i
    let χ : ℤ := (Module.finrank k (Cohomology D₀.obj 0) : ℤ) -
      (Module.finrank k (Cohomology D₀.obj 1) : ℤ) +
      (Module.finrank k (Cohomology D₀.obj 2) : ℤ) - (total : ℤ)
    let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
    let Iold : Y.IdealSheafData := ⨅ i, (p i).ker
    let βold := Iold.blowupToBase
    let _ : Iold.blowup.Over (Spec (.of k)) := ⟨βold ≫ π⟩
    (jetLength (fun a : sH => nH a.val) = total) ∧
    ((Module.finrank k Γ(D₀.obj,⊤) : ℤ) - (total : ℤ) =
      χ + (Module.finrank k (Cohomology D₀.obj 1) : ℤ) -
        (Module.finrank k (Cohomology D₀.obj 2) : ℤ)) ∧
    (∀ J : Finset ι,
      let K : Y.IdealSheafData := ∏ i, (p i).ker ^ (nV i + if i ∈ J then 1 else 0)
      let L := siteTensor ((Scheme.Modules.pullback βold).obj D₀.obj) (K.comap βold).sheaf
      Module.Finite k Γ(L,⊤) ∧
        (Module.finrank k Γ(L,⊤) : ℤ) = outerOnY π p D₀.obj nV J) ∧
    ∃ (bnd : ℤ) (C : ∀ i, OriginalInnerMarkedCharts k (fun a : FOwn i => P₀ i a.val)),
      (∀ i, IsProper (C i).toParameter ∧
        OrdinaryCanonicalAttachingDefects k (C i).ground (C i).toPlane
          (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)))
          (C i).attaching
          ((C i).signedLine (fun a : FOwn i => hWeight i a.val) (nV i))
          ((C i).signedLine (fun a : FOwn i => hWeight i a.val) ((nV i : ℤ)-1))
          (Finset.univ : Finset (FOwn i)) (fun a : FOwn i => P₀ i a.val)
          (fun a : FOwn i => hWeight i a.val) (nV i)) ∧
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
            fixedOuterNativeMinimum π p hbase (fun i => A i) v hv I rfl avoid hp
              coord hKer D₀.obj nV FOwn hWeight P₀ C bnd) ∧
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
          let m (a : sH) : Spec (.of F) ⟶ Y₁ :=
            configurationMark (k := k) (F := F) (X := Y) (Y := Y₁) (I := sH) g H t ht a
          let Q := (Scheme.Modules.pullback g).obj D₀.obj
          let K : Y₁.IdealSheafData := ∏ a : sH, (m a).ker ^ w' a
          let J : Y₁.IdealSheafData := ⨅ a : sH, (m a).ker
          let b := J.blowupToBase
          let _ : J.blowup.Over (Spec (.of F)) := ⟨b ≫ (Y₁ ↘ Spec (.of F))⟩
          let L := siteTensor ((Scheme.Modules.pullback b).obj Q) (K.comap b).sheaf
          Module.Finite F Γ(L,⊤) ∧
            max ((Module.finrank k Γ(D₀.obj,⊤) : ℤ) - (total : ℤ)) 0 ≤
              (Module.finrank F Γ(L,⊤) : ℤ) ∧
            (Module.finrank F Γ(L,⊤) : ℤ) ≤ bnd ∧
            (Subsingleton (Cohomology D₀.obj 2) →
              max (χ + (Module.finrank k (Cohomology D₀.obj 1) : ℤ)) 0 ≤
                (Module.finrank F Γ(L,⊤) : ℤ) ∧
              max χ 0 ≤ (Module.finrank F Γ(L,⊤) : ℤ)) :=
  actual_original_native_theorem_three_one π p hbase distinct P₀ hP₀ sH nH nV D₀

end
end BiranII.NativeOriginalSimultaneousGluing.Literal
