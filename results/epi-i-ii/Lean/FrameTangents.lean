import ProjectiveSlice
import TangentDimension

/-! # The KS map in free centre coordinates, and the same-base counterexample

The affine tangent dual first evaluates on the displacements of the
unframed centres. The resulting velocity list maps linearly to H¹(T)
by the exceptional boundary, with all comparisons made on actual dual
points. The dimension lower bound forces this second map to be an
isomorphism. Hence extra parameters are measured by the kernel of
the evaluation, and the minimal configuration slice has bijective KS.

Keeping even the base and the central surface unchanged, a marked
constant family instead has zero KS. No construction can turn
arbitrary markings into a full slice on that same family when n > 4.
-/

namespace EPI.Incidence.SurfaceTrace
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}}
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open MonoidalClosed EPI.Incidence.NormalDirections.Tangent
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open EPI.Incidence.NormalDirections.Nested
open TauCeti.AlgebraicGeometry.BlowupTower
open EPI.Incidence.NormalDirections EPI.Incidence.PlaneMotion
variable {Y : Scheme.{u}}
open EPI.ExtRow
open EPI.ExtRow.Thickening EPI.Incidence.Coble.NormalPencil
open IsLocalRing EPI.ActualNormalConnecting.Realized
open LineExtension
attribute [-instance] TrivSqZeroExt.algebra' TrivSqZeroExt.module
open Module
open scoped Matrix
open Scheme.IdealSheafData Opposite
open EPI.NativeProductBlowupTower
open RingTheory.Sequence

section
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  [Y.Over (Spec (.of K))] (g : Y ⟶ X) [g.IsOver (Spec (.of K))]

/-- Lift scalars linearly to sections supported on the closed subscheme.
The characterization uses the same stalks as the chart comparison. -/
theorem scalar_velocity :
    ∃ L : K →ₗ[K] Cohomology (imageOfUnit g) 0,
      ∀ (q : unitLine X ⟶ imageOfUnit g) (c : K), element q = L c →
      ∀ y : Y, readUnit g y (q.stalkₗ (g y) (unitStalkLinearEquiv (g y) 1)) =
        algebraMap K (Y.presheaf.stalk y) c := by
  let : Algebra K Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf K).app (op ⊤)).hom.toAlgebra
  let e : Cohomology (imageOfUnit g) 0 ≃ₗ[K] Γ(Y, ⊤) :=
    (g.cohomologyZeroPushforwardBaseLinearEquiv (R := K) (InvertibleSheaf.trivial Y).obj).trans
      ((cohomologyBaseLinearEquivOfIso K (trivialToUnit Y) 0).trans
        ((cohomologyZeroBaseLinearEquiv K Y (unitLine Y)).trans
          (structureSheafSectionsBaseLinearEquiv K Y)))
  refine ⟨e.symm.toLinearMap.comp (Algebra.linearMap K Γ(Y,⊤)), ?_⟩
  intro q c h y
  have eq : e (element q) = baseRingToGlobalSections K Y c := by
    rw [h]
    refine (e.apply_symm_apply _).trans ?_
    exact DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Scheme.baseRingToStructurePresheaf_app_top K Y)) c
  have t : e (element q) = (trivialToUnit Y).hom.app ⊤ (q.app ⊤ (1 : Γ(X,⊤))) := by
    simp only [e, LinearEquiv.trans_apply, structureSheafSectionsBaseLinearEquiv_apply,
      cohomologyBaseLinearEquivOfIso_apply, cohomologyZeroBaseLinearEquiv_naturality,
      Scheme.Hom.cohomologyZeroPushforwardBaseLinearEquiv_apply]
    refine congrArg ((trivialToUnit Y).hom.app ⊤) ?_
    refine ((cohomologyZeroBaseLinearEquiv K Y (InvertibleSheaf.trivial Y).obj).apply_symm_apply
      (cohomologyZeroBaseLinearEquiv K X (imageOfUnit g) (element q))).trans ?_
    refine (cohomologyZeroBaseLinearEquiv_apply K X (imageOfUnit g) (element q)).trans ?_
    exact (cohomologyZeroEquiv _).apply_symm_apply ((imageOfUnit g).unitHomEquivTop q)
  rw [global_velocity, Scheme.algebraMap_stalk_eq_baseRingToStalk,
    Scheme.baseRingToStalk_apply, t.symm, eq]
end

section
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  {ι : Type*} (E : ι → X.IdealSheafData) [HasBiproduct (slots E)]
  [Fintype ι]

/-- A linear list of scalar motions admits a simultaneous linear lift to H⁰. -/
theorem lift_velocities {M : Type*} [AddCommGroup M] [Module K M]
    (c : ι → Fin 2 → M →ₗ[K] K) :
    ∃ L : M →ₗ[K] Cohomology (⨁ (slots E)) 0,
      ∀ (x : M) (v : unitLine X ⟶ ⨁ (slots E)), element v = L x →
        hasVelocity K E v (fun i k => c i k x) := by
  have each (j : ι × Fin 2) := scalar_velocity K (E j.1).subschemeι
  choose f hf using each
  let e := cohomologyBiproductLinearEquiv K (slots E) 0
  let l : M →ₗ[K] ∀ j, Cohomology (slots E j) 0 :=
    LinearMap.pi (fun j => (f j).comp (c j.1 j.2))
  refine ⟨e.symm.toLinearMap.comp l,?_⟩
  intro x v h i k y
  let j := (i,k)
  let q := biproduct.π (slots E) j
  have t : element (v ≫ q) = f j (c i k x) := by
    rw [← map_element, h]
    exact congrFun (e.apply_symm_apply (l x)) j
  refine Eq.trans ?_ (hf j (v ≫ q) _ t y)
  exact congrArg (readUnit (E i).subschemeι y)
    (LinearMap.congr_fun (Hom.stalkₗ_comp v q ((E i).subschemeι y))
      (unitStalkLinearEquiv _ 1)).symm
end

section
variable {ι : Type*} (F : Option (Fin 3) ↪ ι) {R : Type u} [CommRing R] [IsRegularLocalRing R]
  (u : ι → Fin 2 → maximalIdeal R)

/-- The two velocity components of each unframed centre. -/
abbrev Displacements (K : Type u) (F : Option (Fin 3) ↪ ι) :=
  ({i // i ∉ Set.range F} × Fin 2) → K

def freePart : Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R]
    Displacements (ResidueField R) F :=
  LinearMap.pi (fun j => cotangentValue (u j.1.val j.2))

def entry (K : Type u) [Field K] (i : ι) (k : Fin 2) :
    Displacements K F →ₗ[K] K :=
  if h : i ∈ Set.range F then 0 else LinearMap.proj (⟨i,h⟩,k)

theorem entry_free (P : SliceParameters F u)
    (v : Module.Dual (ResidueField R) (CotangentSpace R)) (i : ι) (k : Fin 2) :
    entry F (ResidueField R) i k (freePart F u v) = cotangentValue (u i k) v := by
  by_cases h : i ∈ Set.range F
  · rw [entry,dite_eq_left h]
    obtain ⟨j,rfl⟩ := h
    change 0 = v ((maximalIdeal R).toCotangent (u (F j) k))
    rw [P.fixed,map_zero,map_zero]
  · rw [entry,dite_eq_right h]
    rfl

theorem displacement_dim (K : Type u) [Field K] [Fintype ι] :
    finrank K (Displacements K F) = (Fintype.card ι - 4) * 2 := by
  rw [finrank_pi, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_subtype_compl (fun i => i ∈ Set.range F)]
  have e : Fintype.card {i : ι // i ∈ Set.range F} = 4 :=
    (Fintype.card_range F).trans (by simp)
  rw [e]
end

variable {Z : Scheme.{u}}
section
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  [X.Over (Spec (.of (ResidueField R)))] [Y.Over (Spec (.of (ResidueField R)))]
  (p : Z ⟶ Spec (.of R)) {r : X ⟶ Z}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  (G : Z ⟶ Y) {π : X ⟶ Y} (hg : r ≫ G = π)
  {ι : Type*} (E : ι → X.IdealSheafData) (a : axesOn E (baseForms (ResidueField R) π))
  (F : Option (Fin 3) ↪ ι) (u : ι → Fin 2 → maximalIdeal R)

/-- Track each prescribed dual point, not just some preimage of a velocity. -/
theorem prescribed_motion (H : FixedSlice p G hg E a F u)
    (v : Module.Dual (ResidueField R) (CotangentSpace R)) :
    let K := ResidueField R
    let t := affinePoint s hs base v
    movingCentres K (inclusion K p t b) (directedMap K (closedPoint R) p G t)
      (directed_centre K (closedPoint R) p b G t hg) (parameterOn K (projection K p t)) E a
        (fun i k => cotangentValue (u i k) v) := by
  let K := ResidueField R
  let t := affinePoint s hs base v
  let j := inclusion K p t b
  let l := Limits.pullback.fst p t.val
  have f : j ≫ l = r := Limits.pullback.lift_fst _ _ _
  let z := directed_centre K (closedPoint R) p b G t hg
  refine fun i y => ?_
  obtain ⟨P,hP⟩ := H.charts i y
  refine ⟨P,incidence_pullback K G hg E a i y P (fun k => baseEquation p (u i k)) j l
    f z (parameterOn K (projection K p t)) (fun k => cotangentValue (u i k) v) hP ?_⟩
  intro k
  have h := directed_equation s hs base p v (u i k) (j ((E i).subschemeι y))
  exact h

variable [π.IsOver (Spec (.of (ResidueField R)))] [Smooth p]
  [Smooth (X ↘ Spec (.of (ResidueField R)))] [IsIntegral X]
  [Fintype ι] [HasBiproduct (slots E)] [HasBiproduct (branches E)]
  [(baseForms (ResidueField R) π).IsFinitePresentation]
  [∀ i, ((Scheme.Modules.pullback (E i).subschemeι).obj
    (baseForms (ResidueField R) π)).IsFinitePresentation]
  (comm : G ≫ Y ↘ Spec (.of (ResidueField R)) = p ≫ (Spec (.of R)) ↘ Spec (.of (ResidueField R)))
  (B : BlowupAtlas (ResidueField R) π E a)
  (h : ∀ i, (E i).IsEffectiveCartier)

include comm B h in
/-- In affine tangent coordinates the KS map factors through the
linear boundary of the exceptional velocity sequence. -/
theorem linear_KS (H : FixedSlice p G hg E a F u) :
    ∃ L : Displacements (ResidueField R) F →ₗ[ResidueField R]
      Cohomology (tangent (ResidueField R) X) 1,
      ∀ v, L (freePart F u v) = kodairaSpencer (ResidueField R) (closedPoint R) p b (affinePoint s hs base v) := by
  let K := ResidueField R
  obtain ⟨z,D⟩ := velocity_sequence K π E a B h
  obtain ⟨l,hl⟩ := lift_velocities K E (entry F K)
  refine ⟨(cohomologyMapBaseLinear K X (logSequence K E).f 1).comp
    ((cohomologyδBaseLinear K X D 0 1 rfl).comp l),?_⟩
  intro v
  obtain ⟨m,hm⟩ := (element_bijective _).2 (l (freePart F u v))
  let d := affinePoint s hs base v
  let c := fun i k => cotangentValue (u i k) v
  have := directed_over K (closedPoint R) p G d comm
  let w := directed_centre K (closedPoint R) p b G d hg
  let t := directionParameter K (closedPoint R) p b d
  have ht := direction_induced K (closedPoint R) p b d
  have zero : hasVelocity K E ((0 : unitLine X ⟶ functional (baseForms K π)) ≫ sample E a) 0 := by
    simp [hasVelocity, slotValue]
  have vel : hasVelocity K E m c := by
    have ec : (fun i k => entry F K i k (freePart F u v)) = c :=
      funext fun i => funext (entry_free F u H.coordinates v i)
    exact Eq.mp (congrArg (hasVelocity K E m) ec) (hl _ m hm)
  have mov := moving_charts K _ _ w t _ ht E a 0 m c 0 vel zero
    (by rw [sub_zero]; exact prescribed_motion s hs base p b G hg E a F u H v)
  obtain ⟨f,hf,eq⟩ := chart_comparison (fieldMap K π) (sample E a)
    (directedRow K (closedPoint R) p b d) _ 0 m (total_field_left K _ _ w t) mov
  have := fieldMap_mono K π E a B
  obtain ⟨q,hq⟩ := velocity_quotient (fieldMap K π) _ _ z D
  change cohomologyMap (logSequence K E).f 1 (cohomologyδ D 0 1 rfl (l (freePart F u v))) = _
  rw [← hm]
  have swap := velocity_boundary (fieldMap K π) _ _ z D q hq (element m)
  rw [map_element] at swap
  exact swap.trans (moving_boundary _ _ f (m ≫ q) hf (eq q hq)).symm
end

section
attribute [local instance 3000] groupModule

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] [IsAlgClosed (ResidueField R)]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Smooth p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (hV : Module.finrank (ResidueField R) V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  (hT : IsRegularPointTower _ T)
  [T.toBase.IsOver (Spec (.of (ResidueField R)))]
/-- The KS map of a full slice, with any number of extra smooth
parameters, is projection to the free velocities followed by an
isomorphism. No tangent-space dimension of the base is assumed. -/
theorem frame_KS (H : FullMarkedSlice T p r) :
    let M := marked_plane (ResidueField R) hV T hT
    letI := M.2.1
    letI := M.2.2.1
    letI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
    Module.finrank (ResidueField R) (Cohomology (tangent (ResidueField R) X) 1) = 2 * n - 8 ∧
      ∃ e : Displacements (ResidueField R) H.frame.indices ≃ₗ[ResidueField R]
          Cohomology (tangent (ResidueField R) X) 1,
        ∀ v, e (freePart H.frame.indices H.offsets v) =
          kodairaSpencer (ResidueField R) (closedPoint R) p b (affinePoint s hs base v) := by
  let K := ResidueField R
  have M := marked_plane K hV T hT
  have := M.1
  have := M.2.1
  have := M.2.2.1
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  have := H.integral
  have := H.smooth
  have := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (lt_of_lt_of_eq (by decide) hV.symm)
  have : SmoothOfRelativeDimension 2 ((Proj (homogeneousSubmodule K V)) ↘ Spec (.of K)) := by
    change SmoothOfRelativeDimension 2 (projToSpec K V)
    simpa using smoothOfRelativeDimension_projToSpec K H.basis
  have := SmoothOfRelativeDimension.smooth 2 ((Proj (homogeneousSubmodule K V)) ↘ Spec (.of K))
  have lower := tangent_lower_bound hV T hT H.exceptional H.cartier H.classes H.axes
    (H.atlas T p r)
  obtain ⟨L,eq⟩ := linear_KS s hs base p b H.blowdown H.restricts H.exceptional H.axes
    H.frame.indices H.offsets H.commutes (H.atlas T p r) H.cartier H.relative
  have ks := (FullMarkedSlice.ks_onto s hs base p b hV T hT H).2
  have aff := affinePoint_bijective s hs base
  have surj : Function.Surjective L := by
    intro y
    obtain ⟨d,rfl⟩ := ks y
    obtain ⟨v,rfl⟩ := aff.2 d
    exact ⟨freePart H.frame.indices H.offsets v,eq v⟩
  have := Module.Finite.of_surjective L surj
  have dim : finrank K (Displacements K H.frame.indices) = (n - 4) * 2 := by
    rw [displacement_dim, Fintype.card_fin]
  have bij := OrzechProperty.bijective_of_surjective_of_finrank_le L surj (dim.le.trans lower)
  let e := LinearEquiv.ofBijective L bij
  exact ⟨e.finrank_eq.symm.trans (dim.trans (by omega)),e,eq⟩

/-- Two directions give the same KS class precisely when the
unframed centres have identical velocities. -/
theorem KS_fibres (H : FullMarkedSlice T p r)
    (v w : Module.Dual (ResidueField R) (CotangentSpace R)) :
    let M := marked_plane (ResidueField R) hV T hT
    letI := M.2.1
    letI := M.2.2.1
    letI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
    let f := kodairaSpencer (ResidueField R) (closedPoint R) p b ∘ affinePoint s hs base
    f v = f w ↔ ∀ i, i ∉ Set.range H.frame.indices → ∀ k,
      cotangentValue (H.offsets i k) v = cotangentValue (H.offsets i k) w := by
  obtain ⟨-,e,ee⟩ := frame_KS s hs base p b hV T hT H
  dsimp only [Function.comp_apply]
  rw [← ee, ← ee, e.injective.eq_iff]
  exact ⟨fun h i hi k => congrFun h (⟨i,hi⟩,k),
    fun h => funext fun j => h j.1.val j.1.property j.2⟩

/-- At the minimal base dimension the actual Kodaira–Spencer map is
a linear isomorphism when directions are expressed in the cotangent dual. -/
def MinimalKS : Prop :=
    let M := marked_plane (ResidueField R) hV T hT
    letI := M.2.1
    letI := M.2.2.1
    letI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
    Module.finrank (ResidueField R) (Cohomology (tangent (ResidueField R) X) 1) = 2 * n - 8 ∧
      Function.Bijective (kodairaSpencer (ResidueField R) (closedPoint R) p b) ∧
      ∃ L : Module.Dual (ResidueField R) (CotangentSpace R) ≃ₗ[ResidueField R]
          Cohomology (tangent (ResidueField R) X) 1,
        ∀ v, L v = kodairaSpencer (ResidueField R) (closedPoint R) p b (affinePoint s hs base v)

theorem minimal_slice_KS (H : FullMarkedSlice T p r)
    (dim : Module.finrank (ResidueField R) (CotangentSpace R) = (n - 4) * 2) :
    MinimalKS s hs base p b hV T hT := by
  let K := ResidueField R
  have M := marked_plane K hV T hT
  have := M.1
  have := M.2.1
  have := M.2.2.1
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  obtain ⟨rank,e,ee⟩ := frame_KS s hs base p b hV T hT H
  let L := e.toLinearMap.comp (freePart H.frame.indices H.offsets)
  have eq : ∀ v, L v = kodairaSpencer K (closedPoint R) p b (affinePoint s hs base v) := ee
  have ks := (FullMarkedSlice.ks_onto s hs base p b hV T hT H).2
  have aff := affinePoint_bijective s hs base
  have surj : Function.Surjective L := by
    intro y
    obtain ⟨d,rfl⟩ := ks y
    obtain ⟨v,rfl⟩ := aff.2 d
    exact ⟨v,eq v⟩
  have := Module.Finite.of_surjective L surj
  have dual : Module.finrank K (Module.Dual K (CotangentSpace R)) = (n - 4) * 2 :=
    (Subspace.dual_finrank_eq (K:=K) (V:=CotangentSpace R)).trans dim
  have lower : (n-4)*2 ≤ finrank K (Cohomology (tangent K X) 1) :=
    le_trans (show (n-4)*2 ≤ 2*n-8 by omega) rank.ge
  have bij := OrzechProperty.bijective_of_surjective_of_finrank_le L surj (dual.le.trans lower)
  refine ⟨rank,(Function.Bijective.of_comp_iff _ aff).mp ?_,LinearEquiv.ofBijective L bij,eq⟩
  rwa [show kodairaSpencer K (closedPoint R) p b ∘ affinePoint s hs base = ⇑L from
    funext (fun v => (eq v).symm)]

include s hs base in
/-- On a full slice, the extra base parameters are the only possible
obstruction to injectivity of the Kodaira–Spencer map. -/
theorem KS_bijective_iff (H : FullMarkedSlice T p r) :
    let M := marked_plane (ResidueField R) hV T hT
    letI := M.2.1
    letI := M.2.2.1
    letI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
    Function.Bijective (kodairaSpencer (ResidueField R) (closedPoint R) p b) ↔
      Module.finrank (ResidueField R) (CotangentSpace R) = (n-4)*2 := by
  let K := ResidueField R
  have M := marked_plane K hV T hT
  have := M.2.1
  have := M.2.2.1
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  refine ⟨?_,fun dim => (minimal_slice_KS s hs base p b hV T hT H dim).2.1⟩
  intro bij
  obtain ⟨rk,e,eq⟩ := frame_KS s hs base p b hV T hT H
  let L := e.toLinearMap.comp (freePart H.frame.indices H.offsets)
  have id : ⇑L = kodairaSpencer K (closedPoint R) p b ∘ affinePoint s hs base := funext eq
  have hL : Function.Bijective L := by
    rw [id]
    exact bij.comp (affinePoint_bijective s hs base)
  exact (Subspace.dual_finrank_eq (K:=K) (V:=CotangentSpace R)).symm.trans
    ((LinearEquiv.ofBijective L hL).finrank_eq.trans (rk.trans (by omega)))
end

section
variable {k : Type u} [Field k] [IsAlgClosed k]
   {n : ℕ} (p : Fin n → Fin 3 → k)
   (F : Frame.Marking k p)
   (hne : ∀ i, p i ≠ 0)
   (sep : ∀ i j (c : kˣ), c • p i = p j → i = j)

include hne sep in
/-- Start with arbitrary representatives of ordered distinct projective
points containing a labelled frame. The common coordinates, normalization,
base, central fibre, marked family and the conclusions are all produced. -/
theorem projective_minimal_slice :
    ∃ (A : (Fin 3 → k) ≃ₗ[k] (Fin 3 → k)) (c : Fin n → kˣ),
    let q := fun i => c i • A (p i)
    (∀ i, q i 0 = 1) ∧ Function.Injective q ∧
    (∃ H : Frame.Marking k q, H.indices = F.indices) ∧
    ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularLocalRing R)
      (_ : Algebra (ResidueField R) R) (_ : IsAlgClosed (ResidueField R))
      (e : k ≃+* ResidueField R) (u : Fin n → Fin 2 → maximalIdeal R),
    SliceParameters F.indices u ∧
    RegularParameters (fun z : {i // i ∉ Set.range F.indices} × Fin 2 => u z.1.val z.2) ∧
    Module.finrank (ResidueField R) (CotangentSpace R) = (n - 4) * 2 ∧
    ∃ (hs : Function.RightInverse (algebraMap (ResidueField R) R) (residue R))
      (_ : (Spec (.of R)).Over (Spec (.of (ResidueField R)))),
    ∃ base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) =
      Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)),
    let K := ResidueField R
    let V := Fin 3 → K
    let B := Pi.basisFun K (Fin 3)
    let q₀ := fun i j => e (q i j)
    ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of R)))
      (G : Z ⟶ Proj (homogeneousSubmodule K V))
      (pb : IsPullback G (Z ↘ Spec (.of R))
        (Proj (homogeneousSubmodule K V) ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K R))))
      (o : Spec (.of K)),
    ∃ z : Fin n → (Spec (.of R) ⟶ Z),
      (∀ i, IsClosedImmersion (z i)) ∧
      (∀ i, z i ≫ Z ↘ Spec (.of R) = 𝟙 _) ∧
      Function.Injective (fun i => z i (closedPoint R o)) ∧
      (∀ i, ∃ h : ⊤ ≤ (z i) ⁻¹ᵁ (G ⁻¹ᵁ chart B 0),
        ∀ k, evaluateOn (z i) _ h (G.app (chart B 0) (offset B (q₀ i) k)) = (u i k : R)) ∧
      let J := ∏ i, (z i).ker
      let p := J.blowupToBase ≫ Z ↘ Spec (.of R)
      IsProper p ∧ ∃ (_ : Smooth p) (hV : Module.finrank (ResidueField R) V = 3)
        (X : Scheme.{u}) (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
        (_ : X.Over (Spec (.of (ResidueField R)))) (_ : T.toBase.IsOver (Spec (.of (ResidueField R)))),
        InOrder (fun i => (z i).ker.comap (centralMap pb (closedPoint R) (coefficient_closed hs))) T ∧
        ∃ r : X ⟶ J.blowup,
        IsPullback r T.toBase J.blowupToBase (centralMap pb (closedPoint R) (coefficient_closed hs)) ∧
        ∃ (hT : IsRegularPointTower _ T)
          (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R)),
          TowerMarks (ResidueField R) r T ∧ Nonempty (FullMarkedSlice T p r) ∧
          SliceConclusions p b hV T hT ∧
          MinimalKS (algebraMap (ResidueField R) R) hs base p b hV T hT := by
  obtain ⟨A,c,hn,hi,frame,R,cR,hR,alg,ac,e,u,sp,par,dim,hs,ov,base,Z,oZ,G,pb,o,z,
    cls,sec,inj,off,pr,sm,hV,X,T,oX,overT,ordered,r,sq,hT,b,marks,⟨H⟩,con⟩ :=
    projective_configuration p F hne sep
  exact ⟨A,c,hn,hi,frame,R,cR,hR,alg,ac,e,u,sp,par,dim,hs,ov,base,Z,oZ,G,pb,o,z,
    cls,sec,inj,off,pr,sm,hV,X,T,oX,overT,ordered,r,sq,hT,b,marks,⟨H⟩,con,
    minimal_slice_KS _ hs base _ b hV T hT H dim⟩
end

section
variable {A C : X.Modules}

/-- The connecting class of a row with a split inclusion vanishes. -/
theorem split_boundary (D : ExtRow A (unitLine X)) (f : D.E ⟶ C) (j : A ⟶ C)
    [IsIso j] (t : D.i ≫ f = j) :
    boundaryOne D = 0 := by
  have z : cohomologyMap D.i 1 (boundaryOne D) = 0 :=
    (exact_cohomologyδ_cohomologyMap D.short 0 1 rfl _).mpr ⟨_,rfl⟩
  have e := (cohomologyFunctor X 1).map_comp D.i (f ≫ inv j)
  rw [← Category.assoc,t,IsIso.hom_inv_id,CategoryTheory.Functor.map_id,
    cohomologyFunctor_map,cohomologyFunctor_map] at e
  have k := ConcreteCategory.congr_hom e (boundaryOne D)
  change boundaryOne D = cohomologyMap (f ≫ inv j) 1 (cohomologyMap D.i 1 (boundaryOne D)) at k
  rwa [z, map_zero] at k
end

section
variable {K : Type u} [Field K] {S : Scheme.{u}} [S.Over (Spec (.of K))]
  (s : Spec (.of K) ⟶ S) [X.Over (Spec (.of K))]
  (p : Y ⟶ S) {r : X ⟶ Y} (b : IsPullback r (X ↘ Spec (.of K)) p s)
  [Smooth p] [Smooth (X ↘ Spec (.of K))]

/-- A retraction over the field forces every KS class to vanish, even at
positive base dimension. The retraction need not preserve any frame. -/
theorem retracted_KS (G : Y ⟶ X) (hg : r ≫ G = 𝟙 X)
    (comm : G ≫ X ↘ Spec (.of K) = p ≫ S ↘ Spec (.of K))
    (v : Directions K s) :
    kodairaSpencer K s p b v = 0 := by
  have := directed_over K s p G v comm
  let w := directed_centre K s p b G v hg
  let t := directionParameter K s p b v
  have : IsIso (fieldMap K (𝟙 X)) := by unfold fieldMap transposeMap; infer_instance
  exact split_boundary (directedRow K s p b v) _ _ (total_field_left K _ _ w t)
end

section
attribute [local instance 3000] groupModule

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] [IsAlgClosed (ResidueField R)]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Smooth p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (hV : Module.finrank (ResidueField R) V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  (hT : IsRegularPointTower _ T)
  [T.toBase.IsOver (Spec (.of (ResidueField R)))]
include s hs base in
/-- Keeping the base, the surface, and all marked classes fixed, the
constant family has zero KS and cannot be a full slice for n > 4. -/
theorem same_base_contrast (hn : 4 < n) (H : FullMarkedSlice T p r) :
    let M := marked_plane (ResidueField R) hV T hT
    letI := M.2.1
    letI := M.2.2.1
    letI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
    let K := ResidueField R
    Function.Surjective (kodairaSpencer K (closedPoint R) p b) ∧
    ∃ (Z : Scheme.{u}) (p' : Z ⟶ Spec (.of R)) (G : Z ⟶ X)
      (_ : IsPullback G p' (X ↘ Spec (.of K)) ((Spec (.of R)) ↘ Spec (.of K)))
      (_ : IsProper p') (_ : Smooth p') (j : X ⟶ Z)
      (b' : IsPullback j (X ↘ Spec (.of K)) p' (closedPoint R)),
    j ≫ G = 𝟙 X ∧ TowerMarks K j T ∧
      (∀ v, kodairaSpencer K (closedPoint R) p' b' v = 0) ∧
      ¬Function.Surjective (kodairaSpencer K (closedPoint R) p' b') ∧
      IsEmpty (FullMarkedSlice T p' j) := by
  let K := ResidueField R
  have M := marked_plane K hV T hT
  have := M.1
  have := M.2.1
  have := M.2.2.1
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  let q := X ↘ Spec (.of K)
  let g := (Spec (.of R)) ↘ Spec (.of K)
  have sect : closedPoint R ≫ g = 𝟙 _ := by
    let : Algebra (ResidueField R) R := s.toAlgebra
    exact (congrArg (closedPoint R ≫ ·) base).trans (coefficient_closed (R:=R) hs)
  let P := IsPullback.of_hasPullback q g
  let j := centralMap P (closedPoint R) sect
  have bj := centralMap_square P (closedPoint R) sect
  have left := centralMap_left P (closedPoint R) sect
  let p' := Limits.pullback.snd q g
  let G := Limits.pullback.fst q g
  have : Smooth p' := by unfold p' q; infer_instance
  have : IsProper p' := by unfold p' q; infer_instance
  have van := retracted_KS (closedPoint R) p' bj G left P.w
  have nt : Nontrivial (Cohomology (tangent K X) 1) := by
    refine Module.nontrivial_of_finrank_pos (R:=K) ?_
    have := H.integral
    have := H.smooth
    have lower := tangent_lower_bound hV T hT H.exceptional H.cartier H.classes H.axes
      (H.atlas T p r)
    exact lt_of_lt_of_le (by omega) lower
  have no : ¬Function.Surjective (kodairaSpencer K (closedPoint R) p' bj) := by
    intro onto
    obtain ⟨w,hw⟩ := exists_ne (0 : Cohomology (tangent K X) 1)
    obtain ⟨v,rfl⟩ := onto w
    exact hw (van v)
  refine ⟨(FullMarkedSlice.ks_onto s hs base p b hV T hT H).2,
    _,p',G,P,‹IsProper p'›,‹Smooth p'›,j,bj,left,tower_marks_of_retraction T j G left,van,no,?_⟩
  exact ⟨fun H' => no (FullMarkedSlice.ks_onto s hs base p' bj hV T hT H').2⟩
end

end
end EPI.Incidence.SurfaceTrace
