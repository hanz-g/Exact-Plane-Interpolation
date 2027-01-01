import EPIPaperIActualTangentCone

/-! A homogeneous linear equation has its entire support in every chart where the corresponding coordinate of its root is nonzero. -/
namespace EPI.Incidence.Coble.MarkLine
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing
variable {U : Ten → Fin 2 → K} {j : Ten}
variable (d : Separated U) (L : ProjectiveMarks.Window U j) (i : Fin 2)

open EPI.Incidence.Coble.ProjCoordinates (single single_X)
open EPI.Incidence.Coble.LineScheme (pull opposite)

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom pivot free)
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Torsion
open EPI.PolynomialJet EPI.Leading
open EPI.Incidence.Coble.Hypersurface (principal)
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

variable {u w : Fin 2 → K}

theorem on_one_open {X Y : Scheme.{u}} (p : Y ⟶ X) [IsOpenImmersion p]
    {I J : X.IdealSheafData} (r : I.comap p = J.comap p)
    (a : (I.support : Set X) ⊆ Set.range p) (b : (J.support : Set X) ⊆ Set.range p) : I = J := by
  apply ExceptionalWeight.equal_locally
  intro x
  by_cases c : x ∈ Set.range p
  · exact ⟨Y,p,inferInstance,c,r⟩
  let R : X.Opens := I.support.compl ⊓ J.support.compl
  have z : x ∈ R := ⟨fun t => c (a t),fun t => c (b t)⟩
  refine ⟨_,R.ι,inferInstance,⟨⟨x,z⟩,rfl⟩,?_⟩
  have e : I.comap R.ι = ⊤ := (comap_eq_top_iff _ _).mpr (top_unique (fun y _ => y.2.1))
  exact e.trans ((comap_eq_top_iff J R.ι).mpr (top_unique (fun y _ => y.2.2))).symm

theorem linear_support (i : Fin 2) (h : u i ≠ 0) :
    ((linear u).support : Set (space K 1)) ⊆ Set.range (inclusion K i) := by
  intro x z
  obtain ⟨k,y,rfl⟩ := ProjCoordinates.covered x
  have v : y ∈ ((linear u).comap (inclusion K k)).support := by rw [support_comap]; exact z
  rw [linear,Hypersurface.restrict,Hypersurface.localIdeal] at v
  have r : Hypersurface.equation (vanishAt u) k ∈ y.asIdeal := by
    by_contra t
    exact (show y ∈ (Hypersurface.principal (Hypersurface.equation (vanishAt u) k)).support.compl
      by rw [Saturation.open_spec];exact t) v
  change y ∈ inclusion K k ⁻¹ᵁ (inclusion K i).opensRange
  rw [ProjCoordinates.preimage]
  change ProjCoordinates.coords K k i ∉ y.asIdeal
  have m (a : K) : ProjCoordinates.dehom K k (C a) = C a :=
    (ProjCoordinates.dehom K k).commutes a
  rw [Hypersurface.equation,vanishAt,map_sub,map_mul,map_mul,m,m,
    ProjCoordinates.dehom_X,ProjCoordinates.dehom_X] at r
  intro q
  have b : ∀ j, ProjCoordinates.coords K k j ∈ y.asIdeal := by
    have f : IsUnit (C (u i) : Linear K) := (isUnit_iff_ne_zero.mpr h).map C
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl|rfl
    · have s := y.asIdeal.sub_mem (y.asIdeal.mul_mem_left (C (u 1)) q) r
      rw [sub_sub_cancel] at s
      have l := (Ideal.unit_mul_mem_iff_mem _ f).mp s
      intro j
      fin_cases j
      · exact q
      exact l
    have s := y.asIdeal.add_mem r (y.asIdeal.mul_mem_left (C (u 0)) q)
    rw [sub_add_cancel] at s
    have l := (Ideal.unit_mul_mem_iff_mem _ f).mp s
    intro j
    fin_cases j
    · exact l
    exact q
  have d := b k
  rw [ProjCoordinates.pivot] at d
  exact y.isPrime.ne_top (y.asIdeal.eq_top_of_isUnit_mem d isUnit_one)

end
end EPI.Incidence.Coble.MarkLine
