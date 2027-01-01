import EPIPaperICommonNullPrimePencil093

/-! Paper I, Lemma 4.2. Recover a positive integral multiplier and identify each member as an ideal sheaf. -/

namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge IntegralFiber
open Copies (SpecOf)
open TauCeti.AlgebraicGeometry (CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Image

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor)
open TauCeti.AlgebraicGeometry (projectiveLine)
attribute [local instance] overClosed

section
/-! The orthogonality form also covers arbitrary positive real multipliers. -/
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K}
variable {T : FastContacts.Family e v f}
variable (H : LocalModel e v f s P T)

/-- Vanishing of the pairing is enough: strict futurity and the
primitive integral coordinate recover the positive multiplier. -/
theorem codim_orthogonal (x : CodimensionOnePoint (general v)) {F : Div}
    (u : Primitive F)
    (k : 0 < Kdot (primeVector (H.rigid.1.marks.inj (sites_injective e)) x))
    (r : pair F (projection (primeVector (H.rigid.1.marks.inj (sites_injective e)) x)) = 0) :
    PrimePencil v F (primeVector (H.rigid.1.marks.inj (sites_injective e)) x) := by
  let i := H.rigid.1.marks.inj (sites_injective e)
  obtain ⟨q,hq,g⟩ := u.coordinate (H.rigid.1.strict_bound.component (codim_component i x)) r
  refine (codim_classified H x u (q:=q.toNat) k ?_).2
  rw [← natCast_zsmul F,Int.toNat_of_nonneg hq.le]
  exact g
end

section
/-! A one-dimensional system has at most one reduced prime representative, with the actual ideal determined. -/
variable {k : Type u} [Field k] {w : Ten → k × k} (i : Function.Injective w)

theorem codim_other {X : Scheme.{u}} {x y : CodimensionOnePoint X} (h : x ≠ y) :
    y.val ∈ (closureIdeal x).support.compl := by
  change y.val ∉ (closureIdeal x).support
  rw [closureIdeal,← SetLike.mem_coe,coe_support_vanishingIdeal,Closeds.coe_mk]
  exact fun t => h (TauCeti.AlgebraicGeometry.CodimensionOnePoint.eq_of_specializes
    (specializes_iff_mem_closure.mpr t))

theorem codim_unique {x y : CodimensionOnePoint (general w)} {A : Div}
    (h : divisor (codim_cartier i x) = signed i A)
    (g : divisor (codim_cartier i y) = signed i A)
    (n : betti k (signed i A) 0 = 1) : x = y := by
  by_contra d
  obtain ⟨L,e⟩ := mk_surjective (signed i A)
  obtain ⟨s,hs⟩ := member_nonvanishing (codim_cartier i x) (h.trans e.symm)
  obtain ⟨t,ht⟩ := member_nonvanishing (codim_cartier i y) (g.trans e.symm)
  have v : s ≠ 0 := by
    intro a
    have b : y.val ∈ L.obj.nonvanishingLocus s := hs.symm ▸ codim_other d
    rw [a,Scheme.Modules.nonvanishingLocus_zero] at b
    exact b
  rw [← e,betti_zero] at n
  obtain ⟨u,hu⟩ := exists_smul_eq_of_finrank_eq_one n v t
  have r : x.val ∈ L.obj.nonvanishingLocus t := ht.symm ▸ codim_other (Ne.symm d)
  rw [← hu] at r
  change x.val ∈ L.obj.nonvanishingLocus
    (baseRingToGlobalSections k (general w) u • s) at r
  rw [Scheme.Modules.nonvanishingLocus_smul,hs] at r
  have a : x.val ∈ (closureIdeal x).support := by
    rw [closureIdeal,← SetLike.mem_coe,coe_support_vanishingIdeal,Closeds.coe_mk]
    exact subset_closure rfl
  exact r.2 a
end

section
/-! Uniqueness as a subscheme in the complete linear system. -/
variable {k : Type u} [Field k] [Infinite k] {w : Ten → k × k} (i : Function.Injective w)

/-- Uniqueness in the linear system, for every effective Cartier
ideal without first choosing a prime decomposition. -/
theorem unique_effective (p : StrictBound w)
    {A : Div} (u : Primitive (projection A)) {x : CodimensionOnePoint (general w)}
    (h : divisor (codim_cartier i x) = signed i A) (n : betti k (signed i A) 0 = 1)
    {I : (general w).IdealSheafData} (c : I.IsEffectiveCartier)
    (a : divisor c = signed i A) : I = closureIdeal x := by
  obtain ⟨y,rfl⟩ := actual_primitive_projection_cartier_prime i p c a u
  exact congrArg closureIdeal (codim_unique i a h n)
end

section
/-! Intrinsic definitions of unique members and exceptional curves. -/
variable {k : Type u} [Field k] [Infinite k] {w : Ten → k × k} (i : Function.Injective w)

/-- Intrinsic conclusions on the two actual integral curves. -/
def UniqueMember {k : Type u} [Field k] {w : Ten → k × k} (j : Function.Injective w)
    (A : Div) (x : CodimensionOnePoint (general w)) : Prop :=
  divisor (codim_cartier j x) = signed j A ∧
  IsIntegral (closureIdeal x).subscheme ∧
  betti k (signed j A) 0 = 1 ∧
  ∀ (I : (general w).IdealSheafData) (c : I.IsEffectiveCartier),
    divisor c = signed j A → I = closureIdeal x

def IsExceptionalCurve {k : Type u} [Field k] {w : Ten → k × k} (j : Function.Injective w)
    (y : CodimensionOnePoint (general w)) : Prop :=
  classIntersectionNumber k (general w) (divisor (codim_cartier j y))
    (divisor (codim_cartier j y)) = -1 ∧
  ∃ z : (closureIdeal y).subscheme ≅ projectiveLine k, z.hom.IsOver (Spec (.of k))

theorem unique_member (p : StrictBound w) {A : Div} (u : Primitive (projection A))
    {x : CodimensionOnePoint (general w)} (h : divisor (codim_cartier i x) = signed i A)
    (n : betti k (signed i A) 0 = 1) : UniqueMember i A x :=
  ⟨h,inferInstance,n,fun _ c => unique_effective i p u h n c⟩
end

end
end EPI.Incidence.Coble.GeometricNef
