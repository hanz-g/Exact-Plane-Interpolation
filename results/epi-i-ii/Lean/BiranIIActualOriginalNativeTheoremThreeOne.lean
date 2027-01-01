import BiranIIActualOriginalFixedOuterNativeMinimum
import BiranIIActualOriginalOuterCornersOfficialBounds
import BiranIIJointSimultaneousGluing

/-! Paper II, Theorem 3.1 on the actual original marked components. Same old finite blowup and
all actual selected ordinary inner signed lines; both printed signed maxima and actual M_phi
minimum on a dense projective chart, with arbitrary true line identifications. All phi lower,
the actual general new ordinary weighted blowup H0 bounded in the original field or any field
extension; no h2 assumption for the first lower/upper bound. The h2=0 printed refinement retains
chi+h1 rather than weakening to chi. -/
namespace BiranII.NativeOriginalSimultaneousGluing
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

def originalNativeSimultaneousGluingResult
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (P₀ : ∀ i, Marks i → k × k)
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ) (nV : ι → ℕ)
    (D₀ : InvertibleSheaf Y) : Prop :=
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
              max χ 0 ≤ (Module.finrank F Γ(L,⊤) : ℤ))

theorem actual_original_native_theorem_three_one
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (P₀ : ∀ i, Marks i → k × k) (hP₀ : ∀ i, Function.Injective (P₀ i))
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ) (nV : ι → ℕ)
    (D₀ : InvertibleSheaf Y) :
    originalNativeSimultaneousGluingResult π p hbase P₀ sH nH nV D₀ := by
  classical
  unfold originalNativeSimultaneousGluingResult
  intro overY smoothY properY fm fM FOwn hWeight T total χ infK Iold βold overX
  let _ : Y.Over (Spec (.of k)) := overY
  let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) := smoothY
  let _ : IsProper (Y ↘ Spec (.of k)) := properY
  let _ : ∀ i, Finite (Marks i) := fm
  let _ : ∀ i, Fintype (Marks i) := fM
  let _ : Infinite k := infK
  let _ : Iold.blowup.Over (Spec (.of k)) := overX
  have hD₀ := EPI.ExtRow.Thickening.frames_line D₀
  let _ : D₀.obj.IsFinitePresentation :=
    (actual_native_cofinal_line_finitePresentation_and_quasicoherent D₀.obj hD₀).1
  let _ : Module.Finite k (Cohomology D₀.obj 0) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper k D₀.obj 0
  have hFinite : Module.Finite k Γ(D₀.obj,⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k Y D₀.obj)
  have hCoh : (Module.finrank k (Cohomology D₀.obj 0) : ℤ) =
      (Module.finrank k Γ(D₀.obj,⊤) : ℤ) :=
    congrArg (fun a : ℕ => (a : ℤ)) (cohomologyZeroBaseLinearEquiv k Y D₀.obj).finrank_eq
  have hIndex : (Module.finrank k Γ(D₀.obj,⊤) : ℤ) - (total : ℤ) =
      χ + (Module.finrank k (Cohomology D₀.obj 1) : ℤ) -
        (Module.finrank k (Cohomology D₀.obj 2) : ℤ) := by
    dsimp only [χ]
    omega
  have hS : (Finset.univ : Finset ι).sigma FOwn = sH := by
    ext a
    rcases a with ⟨i,a⟩
    simp [FOwn]
  have hPart : total = ∑ a ∈ sH, tri (nH a) := by
    calc
      total = ∑ i, ∑ a ∈ FOwn i, tri (nH ⟨i,a⟩) := by
        change (∑ i, jetLength (fun a : FOwn i => nH ⟨i,a.val⟩)) = _
        apply Finset.sum_congr rfl
        intro i _hi
        unfold jetLength
        exact Finset.sum_coe_sort (FOwn i) (fun a : Marks i => tri (nH ⟨i,a⟩))
      _ = ∑ a ∈ sH, tri (nH a) :=
        (Finset.sum_sigma (Finset.univ : Finset ι) FOwn (fun a => tri (nH a))).symm.trans
          (congrArg (fun ss : Finset (Σ i, Marks i) => ∑ a ∈ ss, tri (nH a)) hS)
  have hLen : jetLength (fun a : sH => nH a.val) = total := by
    unfold jetLength
    exact (Finset.sum_coe_sort sH (fun a : Σ i, Marks i => tri (nH a))).trans hPart.symm
  have hOuter := actual_original_outer_all_corner_hZero π p hbase distinct D₀ nV hFinite
  have hJoint := original_surface_simultaneous_gluing π p hbase distinct P₀ hP₀ sH nH nV
    D₀.obj hD₀ hFinite
  obtain ⟨u,_hu,hMax,hOuterCharts,G,hG,hGD,ht₀,hAll⟩ := hJoint
  let bnd := u + ∑ i, (finrank k (ker (atSites (fun a : FOwn i => hWeight i a.val)
    (fun a : FOwn i => P₀ i a.val) (nV i))) : ℤ)
  have hInner (i : ι) := actual_original_ordinary_inner_marked_charts k
    (fun a : FOwn i => P₀ i a.val) (fun a : FOwn i => hWeight i a.val)
    (nV i) ((hP₀ i).comp Subtype.val_injective)
  choose C hProper hOrd using hInner
  refine ⟨hLen,hIndex,hOuter,bnd,C,fun i => ⟨hProper i,hOrd i⟩,?_,G,hG,hGD,ht₀,?_⟩
  · obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEt,hKer,hOld⟩ := hOuterCharts
    let _ : ∀ i, Algebra k (A i) := alg
    let _ : ∀ i, IsOpenImmersion (v i) := hOpen
    let I := ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker
    refine ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEt,hKer,?_⟩
    exact actual_original_fixed_outer_native_minimum π p hbase (fun i => A i) v hv I rfl
      avoid owns coord hKer D₀.obj nV FOwn hWeight P₀ C bnd hOld hOrd hMax
  · intro F instF instAlg Y₁ overY₁ g H t ht x hGx hd m Q K J b overZ L
    let _ : Y₁.Over (Spec (.of F)) := overY₁
    let _ : J.blowup.Over (Spec (.of F)) := overZ
    have hd' : t x ∈ orderedDistinctOpen (Y ↘ Spec (.of k)) (Fintype.card sH) := hd
    have hBase : ordinaryBoundsAt (k := k) (F := F) (X := Y) (Y := Y₁) (ι := sH)
        g H t ht x hd' (fun a : sH => nH a.val) D₀.obj bnd :=
      hAll F g H t ht x hGx hd
    have h := actual_native_ordinary_bounds_at_official
      (k := k) (F := F) (X := Y) (Y := Y₁) (ι := sH)
      g H t ht x hd' (fun a : sH => nH a.val) D₀ bnd hBase
    obtain ⟨hFin,hUp,hLow,_hEuler⟩ := h
    have hLower : max ((Module.finrank k Γ(D₀.obj,⊤) : ℤ) - (total : ℤ)) 0 ≤
        (Module.finrank F Γ(L,⊤) : ℤ) := by
      have hLow' : max ((Module.finrank k Γ(D₀.obj,⊤) : ℤ) -
        (jetLength (fun a : sH => nH a.val) : ℤ)) 0 ≤
          (Module.finrank F Γ(L,⊤) : ℤ) := hLow
      rw [hLen] at hLow'
      exact hLow'
    refine ⟨hFin,hLower,hUp,?_⟩
    intro h₂
    let _ : Subsingleton (Cohomology D₀.obj 2) := h₂
    have hZero : (Module.finrank k (Cohomology D₀.obj 2) : ℤ) = 0 :=
      congrArg (fun a : ℕ => (a : ℤ)) Module.finrank_zero_of_subsingleton
    have hExact : χ + (Module.finrank k (Cohomology D₀.obj 1) : ℤ) =
        (Module.finrank k Γ(D₀.obj,⊤) : ℤ) - (total : ℤ) := by omega
    have hPlus : max (χ + (Module.finrank k (Cohomology D₀.obj 1) : ℤ)) 0 ≤
        (Module.finrank F Γ(L,⊤) : ℤ) := by
      rw [hExact]
      exact hLower
    have hNonneg : χ ≤ χ + (Module.finrank k (Cohomology D₀.obj 1) : ℤ) := by omega
    exact ⟨hPlus,(max_le_max hNonneg le_rfl).trans hPlus⟩

end
end BiranII.NativeOriginalSimultaneousGluing
