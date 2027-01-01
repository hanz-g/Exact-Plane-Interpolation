import BiranIIOriginalOrdinaryInnerPlaneMarkedRoster

/-! Rigid dependent realization of the original marked inner plane.
Its fields are exactly the actual affine charts of A's already proved
OrdinaryInnerPlaneMarkedWitness, NOT a new choice of plane, points,
weight, degree, or abstract rank data. The derived strict Rees surface,
its original signed lines and its attaching divisor are definitionally
those in that witness. This packages each chart choice across the
literal original dependent finite roster before simultaneous gluing. -/
namespace BiranII.NativeOriginalOrdinaryInnerRealization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalOrdinaryInnerPlaneMarkedRoster
open BiranII.OriginalSurfaceMarkedCoordinateRoster BiranII.OriginalFirstRelativeProperEtale
open BiranII.OriginalOrdinaryPlaneAttachingDefects BiranII.OriginalOrdinaryPlaneAttachingMarkedRestriction
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalFirstPrebaseStrictSurfaceImage BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalTauFirstPlaneLabels BiranII.ProjectiveLabelledHyperplaneMap
open EPI.ActualPolynomialPlaneStructure EPI.ActualPolynomialPlaneRationalMarks
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open EPI.ActualSiteTensorSection AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [Field k]
local notation "G" => MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
local notation "Y" => Proj G
local notation "π₀" => Proj.toSpecCoeff (R := k) G
variable {ν : Type u} [Fintype ν]
variable (m : ν → k × k)
local notation "p₀" => (fun a : ν => actualPolynomialPlaneMark k (m a))
local notation "hb₀" => (fun a : ν => actual_polynomial_plane_mark_over_ground k (m a))

structure OriginalInnerMarkedCharts where
  A : ν → CommRingCat.{u}
  alg : ∀ a, Algebra k (A a)
  v : ∀ a, Spec (A a) ⟶ Y
  hv : let _ : ∀ a, Algebra k (A a) := alg
    ∀ a, v a ≫ π₀ = Spec.map (CommRingCat.ofHom (algebraMap k (A a)))
  hOpen : ∀ a, IsOpenImmersion (v a)
  owns : ∀ a, Set.range (p₀ a) ⊆ Set.range (v a)
  coord : let _ : ∀ a, Algebra k (A a) := alg
    ∀ a, MvPolynomial (Fin 2) k →ₐ[k] A a
  avoid : ∀ a b : ν, b ≠ a → Disjoint (Set.range (v a)) (Set.range (p₀ b))
  hEtale : let _ : ∀ a, Algebra k (A a) := alg
    ∀ a, Etale (Spec.map (CommRingCat.ofHom (coord a).toRingHom))
  hKer : let _ : ∀ a, Algebra k (A a) := alg
    let _ : ∀ a, IsOpenImmersion (v a) := hOpen
    ∀ a, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v a) (p := p₀ a) (hp := owns a) (π := π₀) (hv := hv a) (hpk := hb₀ a)).toRingHom =
        Ideal.span (Set.range fun b : Fin 2 => coord a (MvPolynomial.X b))

namespace OriginalInnerMarkedCharts
variable {k m} (C : OriginalInnerMarkedCharts k m)

def centre (_C : OriginalInnerMarkedCharts k m) : (pullback π₀ (originalParameterProjection k)).IdealSheafData :=
  ⨅ a, (originalSurfaceZeroRosterMark (π := π₀) (p := p₀) (hbase := hb₀) a).ker

def ambient : Scheme.{u} := by
  let _ : ∀ a, Algebra k (C.A a) := C.alg
  let _ : ∀ a, IsOpenImmersion (C.v a) := C.hOpen
  exact originalFirstGluedRees (π := π₀) (A := fun a => C.A a) (v := C.v)
    (hv := C.hv) (I := C.centre) (p := p₀) (hbase := hb₀) (hI := rfl)
    (avoid := C.avoid) (owns := C.owns)

def projection : C.ambient ⟶ pullback π₀ (originalParameterProjection k) := by
  let _ : ∀ a, Algebra k (C.A a) := C.alg
  let _ : ∀ a, IsOpenImmersion (C.v a) := C.hOpen
  exact originalFirstGluedToProduct (π := π₀) (A := fun a => C.A a) (v := C.v)
    (hv := C.hv) (I := C.centre) (p := p₀) (hbase := hb₀) (hI := rfl)
    (avoid := C.avoid) (owns := C.owns)

def toParameter : C.ambient ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  C.projection ≫ pullback.snd π₀ (originalParameterProjection k)

def strictIdeal : C.ambient.IdealSheafData := by
  let _ : ∀ a, Algebra k (C.A a) := C.alg
  let _ : ∀ a, IsOpenImmersion (C.v a) := C.hOpen
  exact originalFirstPrebaseStrictSurfaceImageIdeal (π := π₀) (A := fun a => C.A a)
    (v := C.v) (hv := C.hv) (I := C.centre) (p := p₀) (hbase := hb₀) (hI := rfl)
    (avoid := C.avoid) (owns := C.owns)

def B : Scheme.{u} := C.strictIdeal.subscheme

def toPlane : C.B ⟶ Y :=
  C.strictIdeal.subschemeι ≫ (C.projection ≫ pullback.fst π₀ (originalParameterProjection k))

def ground : C.B ⟶ Spec (CommRingCat.of k) := C.toPlane ≫ π₀

def weightedIdeal (n : ν → ℕ) : C.ambient.IdealSheafData :=
  ∏ a ∈ (Finset.univ : Finset ν),
    (((originalSurfaceZeroRosterMark (π := π₀) (p := p₀) (hbase := hb₀) a).ker).comap
      C.projection) ^ n a

def signedLine (n : ν → ℕ) (d : ℤ) : C.B.Modules :=
  siteTensor ((Scheme.Modules.pullback C.toPlane).obj ((Scheme.Modules.pullback (𝟙 Y)).obj (Proj.twistingSheaf G d)))
    ((Scheme.Modules.pullback C.strictIdeal.subschemeι).obj (C.weightedIdeal n).sheaf)

def attaching : C.B.IdealSheafData :=
  ((((projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))).ker).comap
    (𝟙 Y)).comap C.toPlane)

end OriginalInnerMarkedCharts

theorem actual_original_ordinary_inner_marked_charts
    [Infinite k] (n : ν → ℕ) (d : ℕ) (hm : Function.Injective m) :
    ∃ C : OriginalInnerMarkedCharts k m,
      IsProper C.toParameter ∧
      OrdinaryCanonicalAttachingDefects k C.ground C.toPlane (𝟙 Y)
        C.attaching (C.signedLine n d) (C.signedLine n ((d : ℤ)-1))
        (Finset.univ : Finset ν) m n d := by
  classical
  have h := actual_original_ordinary_inner_plane_marked_witness k m n d hm
  unfold OrdinaryInnerPlaneMarkedWitness at h
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,hProper,hOrd⟩ := h
  let C : OriginalInnerMarkedCharts k m := ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer⟩
  exact ⟨C,hProper,hOrd⟩

end
end BiranII.NativeOriginalOrdinaryInnerRealization
