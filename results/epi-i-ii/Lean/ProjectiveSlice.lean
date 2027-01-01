import ConfigurationRing

/-! # Ordered points in projective coordinates

Two elementary shears suffice to put any finite set of points into a
single affine chart. They also work in positive characteristic. A
projectivity and a separate nonzero scaling of each representative
preserve the indices of the given frame.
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
variable {k : Type u} [Field k] {n : ℕ}

theorem avoid_cancellations [Infinite k] (a b : Fin n → k) :
    ∃ t : k, ∀ i, a i + t * b i = 0 → a i = 0 ∧ b i = 0 := by
  obtain ⟨t,h⟩ := (Set.finite_range (fun i => -a i / b i)).exists_notMem
  refine ⟨t,fun i hz => ?_⟩
  have e : b i = 0 := by
    by_contra h'
    apply h
    refine ⟨i,Eq.symm ((eq_div_iff h').mpr ?_)⟩
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
  rw [e,mul_zero,add_zero] at hz
  exact ⟨hz,e⟩

/-- A single simultaneous change of homogeneous coordinates puts
every member of the finite list into the same affine chart. -/
theorem affine_representatives [Infinite k] (p : Fin n → Fin 3 → k)
    (hne : ∀ i, p i ≠ 0) :
    ∃ A : (Fin 3 → k) ≃ₗ[k] (Fin 3 → k), ∀ i, A (p i) 0 ≠ 0 := by
  obtain ⟨t,ht⟩ := avoid_cancellations (fun i => p i 1) (fun i => p i 2)
  obtain ⟨s,hs⟩ := avoid_cancellations (fun i => p i 0) (fun i => p i 1 + t * p i 2)
  let a (c : k) (x : Fin 3 → k) := ![x 0 + c * (x 1 + t * x 2),x 1,x 2]
  have inv (c : k) (x : Fin 3 → k) : a (-c) (a c x) = x := by
    funext j
    fin_cases j <;> simp [a]
  let A : (Fin 3 → k) ≃ₗ[k] (Fin 3 → k) :=
    { toFun := a s
      invFun := a (-s)
      left_inv := inv s
      right_inv := fun x => by simpa only [neg_neg] using inv (-s) x
      map_add' := fun x y => by
        funext j
        fin_cases j <;> simp [a]
        ring
      map_smul' := fun c x => by
        funext j
        fin_cases j <;> simp [a]
        ring }
  refine ⟨A,fun i h => hne i ?_⟩
  obtain ⟨h₀,h₁₂⟩ := hs i h
  obtain ⟨h₁,h₂⟩ := ht i h₁₂
  funext j
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

variable (p : Fin n → Fin 3 → k)

/-- Apply a single change of basis and rescale each representative
individually, without changing which four indices mark the frame. -/
theorem change_frame (F : Frame.Marking k p)
    (A : (Fin 3 → k) ≃ₗ[k] (Fin 3 → k)) (c : Fin n → kˣ) :
    ∃ H : Frame.Marking k (fun i => c i • A (p i)), H.indices = F.indices := by
  let d (j : Fin 3) := c (F.indices (some j))
  let b := F.basis.map A
  refine ⟨⟨F.indices,b.unitsSMul d,?_,?_⟩,rfl⟩
  · intro j
    rw [Basis.unitsSMul_apply,Basis.map_apply,F.basis_eq]
  · intro j
    have h : b.coord j (A (p (F.indices none))) ≠ 0 := by
      change b.repr (A (p (F.indices none))) j ≠ 0
      rw [Basis.map_repr,LinearEquiv.trans_apply,A.symm_apply_apply]
      exact F.off_sides j
    rw [Basis.coord_unitsSMul,Units.smul_def,LinearMap.smul_apply,Units.smul_def,_root_.map_smul]
    exact smul_ne_zero (Units.ne_zero _) (smul_ne_zero (Units.ne_zero _) h)

theorem normalize_points [Infinite k] (F : Frame.Marking k p)
    (hne : ∀ i, p i ≠ 0)
    (sep : ∀ i j (c : kˣ), c • p i = p j → i = j) :
    ∃ (A : (Fin 3 → k) ≃ₗ[k] (Fin 3 → k)) (c : Fin n → kˣ),
      let q := fun i => c i • A (p i)
      (∀ i, q i 0 = 1) ∧ Function.Injective q ∧
        ∃ H : Frame.Marking k q, H.indices = F.indices := by
  obtain ⟨A,ha⟩ := affine_representatives p hne
  let c (i) := (Units.mk0 _ (ha i))⁻¹
  refine ⟨A,c,fun i => ?_,?_,change_frame p F A c⟩
  · change (c i : k) * A (p i) 0 = 1
    exact inv_mul_cancel₀ (ha i)
  intro i j h
  apply sep i j ((c j)⁻¹ * c i)
  apply A.injective
  change c i • A (p i) = c j • A (p j) at h
  rw [Units.smul_def,_root_.map_smul,← Units.smul_def,mul_smul,h,inv_smul_smul]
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
theorem projective_configuration :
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
    (Spec (.of R)) ↘ Spec (.of (ResidueField R)) =
      Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)) ∧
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
          SliceConclusions p b hV T hT := by
  obtain ⟨A,c,hn,hi,H,eq⟩ := normalize_points p F hne sep
  refine ⟨A,c,hn,hi,⟨H,eq⟩,?_⟩
  rw [← eq]
  exact normalized_configuration _ hn hi H
end

end
end EPI.Incidence.SurfaceTrace
