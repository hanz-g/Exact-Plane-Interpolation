import EPIPaperIActualOriginalPrimitiveProjectedCartierPrime
import EPIPaperIActualGeometricPrimeComponentCoordinates
import EPIPaperICommonProjectionLemma093
import EPIPaperICommonNormalPencilGenus093
import EPI.CobleClassified

/-! Paper I, Lemma 4.2. All prime projections, arithmetic genus and the exceptional curve. -/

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
/-! Every codimension-one point on the marked joint surface has an actual component and nonzero projection. -/
variable {k : Type u} [Field k] [Infinite k] {w : Ten → k × k} (i : Function.Injective w)

theorem codim_vector (x : CodimensionOnePoint (general w)) :
    divisor (codim_cartier i x) = signed i (primeVector i x) :=
  (prime_class i x).choose_spec.2.2

theorem codim_component (x : CodimensionOnePoint (general w)) :
    Coble.Component w (primeVector i x) := by
  obtain ⟨A,a,h⟩ := prime_component_coordinates i x
  rwa [signed_injective i ((codim_vector i x).symm.trans h)]

theorem codim_projected (p : StrictBound w) (x : CodimensionOnePoint (general w)) :
    projection (primeVector i x) ≠ 0 := by
  have a := (p.component (codim_component i x)).1
  intro t
  rw [t] at a
  exact (lt_irrefl (0 : ℤ)) a
end

section
/-! The reduced closure is a projective integral curve of dimension exactly one. -/
variable {k : Type u} [Field k] {w : Ten → k × k} (i : Function.Injective w)
include i

theorem codim_curve (x : CodimensionOnePoint (general w)) :
    (closureIdeal x).subscheme.IsCurveOver k := by
  have : IsIntegral (general w) := integral (separate i)
  have : (general w).IsProjectiveOver k := projective (coordsOf w)
  let _ : (closureIdeal x).subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := Scheme.IsProjectiveOver.of_isClosedImmersion k (closureIdeal x).subschemeι
  refine Scheme.isCurveOver_iff.mpr ⟨inferInstance,inferInstance,?_⟩
  have hn : topologicalKrullDim (general w) = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [Nat.cast_ofNat]
    exact dimension (separate i)
  obtain ⟨c,d,hc,hd,hcd⟩ := TauCeti.AlgebraicGeometry.exists_coheight_height k hn x.val
  have hc' : c = 1 := by exact_mod_cast (hc.symm.trans x.property)
  have hv : Order.height x.val = 1 := hd.trans (by exact_mod_cast (by omega : d = 1))
  rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion
    (closureIdeal x).subschemeι,(closureIdeal x).range_subschemeι,closureIdeal,
    coe_support_vanishingIdeal,Closeds.coe_mk,← TauCeti.height_eq_topologicalKrullDim_closure_singleton,hv]
  norm_cast
end

section
/-! Self-intersection and genus on both actual closures. -/
variable {k : Type u} [Field k] [IsAlgClosed k] {w : Ten → k × k} (i : Function.Injective w)
variable {F : Div}

/-- The canonical neighbour really is a copy of the projective line
of square minus one, also when it is one of the exceptional marks. -/
theorem codim_exceptional (x : CodimensionOnePoint (general w))
    (a : Null F) (h : divisor (codim_cartier i x) = signed i (F+Coble.canonical)) :
    classIntersectionNumber k (general w) (divisor (codim_cartier i x))
      (divisor (codim_cartier i x)) = -1 ∧
    ∃ r : (closureIdeal x).subscheme ≅ projectiveLine k, r.hom.IsOver (Spec (.of k)) := by
  obtain ⟨q,g⟩ := geometric_pairing i (codim_cartier i x) h
  refine ⟨q.trans a.shifted_square,?_⟩
  rw [a.shifted_square,a.shifted_k] at g
  have t : curveGenus k (closureIdeal x).subscheme = 0 := by omega
  have := codim_curve i x
  exact (Scheme.finrank_cohomology_one_trivial_eq_zero_iff_exists_iso_projectiveLine
    (k:=k) (X:=(closureIdeal x).subscheme)).mp t

theorem codim_elliptic (x : CodimensionOnePoint (general w))
    (a : Null F) (h : divisor (codim_cartier i x) = signed i F) :
    curveGenus k (closureIdeal x).subscheme = 1 := by
  have g := (geometric_pairing i (codim_cartier i x) h).2
  rw [a.square,a.orth] at g
  omega
end

section
/-! The null-prime classification for every actual codimension-one point. -/
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K}
variable {T : FastContacts.Family e v f}
variable (H : LocalModel e v f s P T)

/-- Work with the actual reduced closures, including the exceptional
curves of the original marking. The integer coordinate on a primitive
ray is forced by primitivity and positivity. -/
theorem codim_classified (x : CodimensionOnePoint (general v))
    {F : Div} (u : Primitive F) {q : ℕ}
    (k : 0 < Kdot (primeVector (H.rigid.1.marks.inj (sites_injective e)) x))
    (r : projection (primeVector (H.rigid.1.marks.inj (sites_injective e)) x) = q • F) :
    q = 1 ∧ PrimePencil v F (primeVector (H.rigid.1.marks.inj (sites_injective e)) x) :=
  u.classified H.rigid.1.marks H.rigid.1.strict_bound (codim_component _ x) k r

omit [IsAlgClosed K] in
theorem joint_codim_ne_zero (x : CodimensionOnePoint (general v)) :
    projection (primeVector (H.rigid.1.marks.inj (sites_injective e)) x) ≠ 0 :=
  codim_projected _ H.rigid.1.strict_bound x
end

end
end EPI.Incidence.Coble.GeometricNef
