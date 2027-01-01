import SmoothSlice
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! # The fixed-frame slice over the local configuration space

The origin in the polynomial displacement chart has the given
coefficient field as its residue field. The coordinates form a regular
system of parameters. Starting with normalized distinct points and a
labelled frame, the construction includes the local base and the
relative plane, as well as the actual surface family and all three
conclusions of Proposition 2.6.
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
variable {σ : Type} (k : Type u) [Field k]

/-- A coefficient-field splitting at the origin of a polynomial chart.
The residue field is identified with the original field by constants. -/
theorem origin_splitting (R : Type u) [CommRing R] [IsLocalRing R]
    [Algebra (MvPolynomial σ k) R]
    [(RingHom.ker (MvPolynomial.eval (0 : σ → k))).IsPrime]
    [IsLocalization.AtPrime R (RingHom.ker (MvPolynomial.eval (0 : σ → k)))] :
    ∃ e : k ≃+* ResidueField R,
      ∀ x, e x = residue R (algebraMap (MvPolynomial σ k) R (MvPolynomial.C x)) := by
  let f := MvPolynomial.eval (0 : σ → k)
  let p := RingHom.ker f
  let S := p.primeCompl
  let g := algebraMap (MvPolynomial σ k) R
  have units (x : S) : IsUnit (f x) := by
    exact isUnit_iff_ne_zero.mpr x.property
  let h : R →+* k := IsLocalization.lift units
  let s := g.comp (MvPolynomial.C (σ:=σ) (R:=k))
  have a (x : k) : h (s x) = x := by
    change h (g (MvPolynomial.C x)) = x
    exact (IsLocalization.lift_eq units _).trans (MvPolynomial.eval_C _)
  have b : Function.Surjective h := fun x => ⟨s x,a x⟩
  have : IsLocalHom h := b.isLocalHom
  let r := IsLocalRing.ResidueField.lift h
  have e : Function.Bijective r := ⟨r.injective,fun x => ⟨residue R (s x),a x⟩⟩
  refine ⟨(RingEquiv.ofBijective r e).symm,fun x => ?_⟩
  apply r.injective
  exact ((RingEquiv.ofBijective r e).apply_symm_apply x).trans (a x).symm
end

section
variable (k : Type u) [Field k] (σ : Type) [Fintype σ]

theorem parameter_count (p : Ideal (MvPolynomial σ k)) [p.IsPrime]
    (R : Type u) [CommRing R] [Algebra (MvPolynomial σ k) R] [IsLocalization.AtPrime R p]
    [IsRegularLocalRing R] (a : σ → maximalIdeal R)
    (coord : ∀ j, (a j : R) = algebraMap (MvPolynomial σ k) R (MvPolynomial.X j)) :
    Module.finrank (ResidueField R) (CotangentSpace R) = Fintype.card σ := by
  have low := (polynomial_independent k p.primeCompl a coord).fintype_card_le_finrank
  refine Nat.le_antisymm ?_ low
  have hi := Ideal.height_le_ringKrullDim_of_isPrime (I:=p)
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height p R,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ← (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance] at hi
  simpa [Nat.card_eq_fintype_card] using hi
end

section
variable (k : Type u) [Field k] [IsAlgClosed k]
   {n : ℕ} (F : Option (Fin 3) ↪ Fin n)

/-- The origin of the polynomial displacement chart supplies a regular
local base of exactly the required dimension, with coefficient field and
the indicated four points fixed. -/
theorem configuration_ring :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularLocalRing R)
      (_ : Algebra (ResidueField R) R) (_ : IsAlgClosed (ResidueField R))
      (_ : k ≃+* ResidueField R) (u : Fin n → Fin 2 → maximalIdeal R),
      Function.RightInverse (algebraMap (ResidueField R) R) (residue R) ∧
      SliceParameters F u ∧ Module.finrank (ResidueField R) (CotangentSpace R) = (n - 4) * 2 := by
  let σ := {i // i ∉ Set.range F} × Fin 2
  let P := MvPolynomial σ k
  let f : P →+* k := MvPolynomial.eval (0 : σ → k)
  let p := RingHom.ker f
  have : p.IsPrime := RingHom.ker_isPrime f
  let R := Localization.AtPrime p
  let g := algebraMap P R
  obtain ⟨e,he⟩ := origin_splitting (σ:=σ) k R
  let s := (g.comp (MvPolynomial.C (σ:=σ) (R:=k))).comp e.symm.toRingHom
  let _ := s.toAlgebra
  have hs : Function.RightInverse (algebraMap (ResidueField R) R) (residue R) := by
    intro x
    exact (he (e.symm x)).symm.trans (e.apply_symm_apply x)
  have alc := IsAlgClosed.of_ringEquiv k _ e
  have mem (j : σ) : g (MvPolynomial.X j) ∈ maximalIdeal R := by
    rw [show g = algebraMap (MvPolynomial σ k) R from rfl,
      IsLocalization.AtPrime.to_map_mem_maximal_iff R p]
    exact MvPolynomial.eval_X (f:=0) j
  let a : σ → maximalIdeal R := fun j => ⟨_,mem j⟩
  let u := fun (i : Fin n) (b : Fin 2) =>
    if h : i ∈ Set.range F then (0 : maximalIdeal R) else a (⟨i,h⟩,b)
  have fixed (j b) : u (F j) b = 0 := by simp [u]
  have free (j : σ) :
      (u j.1.val j.2 : R) = algebraMap (MvPolynomial σ k) R (MvPolynomial.X j) := by
    simp only [u,dite_eq_right j.1.property]
    rfl
  have hσ : Fintype.card σ = (n - 4) * 2 := by
    unfold σ
    rw [Fintype.card_prod,Fintype.card_subtype_compl (fun i => i ∈ Set.range F),
      Fintype.card_range F]
    simp
  have h := parameter_count k σ p R a fun _ => rfl
  exact ⟨R,inferInstance,inferInstance,inferInstance,alc,e,u,hs,
    polynomial_slice k F u p.primeCompl fixed free,h.trans hσ⟩
end

section
variable {k K : Type u} [Field k] [Field K] (e : k ≃+* K)
  {n : ℕ} (q : Fin n → Fin 3 → k)

/-- Transport the same labelled projective frame through the
identification of the coefficient and residue fields. -/
theorem residue_frame (F : Frame.Marking k q) :
    ∃ A : Frame.Marking K (fun i j => e (q i j)), A.indices = F.indices := by
  let f (x : Fin 3 → k) := fun i => e (x i)
  let g (x : Fin 3 → K) := fun i => e.symm (x i)
  have fg (x) : f (g x) = x := by ext; simp [f,g]
  have gf (x) : g (f x) = x := by ext; simp [f,g]
  let l := F.basis.equivFun
  let m : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fun x => f (l (g x))
      invFun := fun x => f (l.symm (g x))
      left_inv := fun x => by simp only [gf,LinearEquiv.symm_apply_apply,fg]
      right_inv := fun x => by simp only [gf,LinearEquiv.apply_symm_apply,fg]
      map_add' := fun x y => by
        have a : g (x+y) = g x + g y := by ext; simp [g]
        rw [a,map_add]
        ext
        simp [f]
      map_smul' := fun c x => by
        have a : g (c • x) = e.symm c • g x := by ext; simp [g]
        rw [a,_root_.map_smul]
        ext
        simp [f] }
  let b := Basis.ofEquivFun m
  have rep (x : Fin 3 → k) (i) : b.coord i (f x) = e (F.basis.coord i x) := by
    change b.repr (f x) i = e (F.basis.repr x i)
    rw [Basis.ofEquivFun_repr_apply]
    change e (l (g (f x)) i) = _
    rw [gf]
    rfl
  refine ⟨⟨F.indices,b,?_,?_⟩,rfl⟩
  · intro i
    apply b.equivFun.injective
    funext j
    change b.coord j (b i) = b.coord j (f (q (F.indices (some i))))
    rw [← F.basis_eq,rep]
    change b.repr (b i) j = e (F.basis.repr (F.basis i) j)
    simp [Finsupp.single_apply,apply_ite e]
  · intro i
    change b.coord i (f (q (F.indices none))) ≠ 0
    rw [rep]
    exact (map_ne_zero_iff e e.injective).mpr (F.off_sides i)
end

section
variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ}
  {F : Option (Fin 3) ↪ Fin n} {u : Fin n → Fin 2 → maximalIdeal R}

/-- At the minimal dimension the free displacement functions are
themselves a regular system of parameters. Includes the zero-dimensional
case of four points. -/
theorem free_parameters (par : SliceParameters F u)
    (dim : Module.finrank (ResidueField R) (CotangentSpace R) = (n - 4) * 2) :
    RegularParameters (fun z : {i // i ∉ Set.range F} × Fin 2 => u z.1.val z.2) := by
  have eq :
      Fintype.card ({i // i ∉ Set.range F} × Fin 2) =
        Module.finrank (ResidueField R) (CotangentSpace R) := by
    rw [dim,Fintype.card_prod,Fintype.card_subtype_compl (fun i => i ∈ Set.range F),
      Fintype.card_range F]
    simp
  have span := par.free.span_eq_top_of_card_eq_finrank' eq
  let b := Basis.mk par.free span.ge
  exact parameters_of_basis _ b (fun i => (Basis.mk_apply par.free span.ge i).symm)
end

section
variable {k : Type u} [Field k] [IsAlgClosed k]
   {n : ℕ} (q : Fin n → Fin 3 → k) (norm : ∀ i, q i 0 = 1)
   (inj : Function.Injective q) (F : Frame.Marking k q)

include norm inj in
/-- For any normalized configuration with its labelled frame, there
exists a fixed-frame slice over an explicit regular local base of
dimension 2(n−4). The plane family, points, ordered central blow-up
and all conclusions of Proposition 2.6 are part of the conclusion. -/
theorem normalized_configuration :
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
  obtain ⟨R,c,r,a,d,e,u,hs,par,dim⟩ := configuration_ring k F.indices
  let K := ResidueField R
  let V := Fin 3 → K
  let B := Pi.basisFun K (Fin 3)
  let P := Proj (homogeneousSubmodule K V)
  let π := P ↘ Spec (.of K)
  let t := Spec.map (CommRingCat.ofHom (algebraMap K R))
  let : (Spec (.of R)).Over (Spec (.of K)) := ⟨t⟩
  let Z := CategoryTheory.Limits.pullback π t
  let G := CategoryTheory.Limits.pullback.fst π t
  let : Z.Over (Spec (.of R)) := ⟨CategoryTheory.Limits.pullback.snd π t⟩
  have pb : IsPullback G (Z ↘ Spec (.of R)) π t := IsPullback.of_hasPullback _ _
  let q₀ := fun i j => e (q i j)
  have hq (i) : q₀ i 0 = 1 := by simp [q₀,norm]
  have hi : Function.Injective q₀ := by
    intro i j h
    exact inj (funext fun a => e.injective (congrFun h a))
  obtain ⟨A,ha⟩ := residue_frame e q F
  let o : Spec (.of K) := Classical.arbitrary _
  exact ⟨R,c,r,a,d,e,u,par,free_parameters par dim,dim,hs,inferInstance,rfl,Z,inferInstance,G,pb,o,
    full_frame_proposition G pb rfl hs o B q₀ hq A u hi (by rw [ha]; exact par)⟩
end

end
end EPI.Incidence.SurfaceTrace
