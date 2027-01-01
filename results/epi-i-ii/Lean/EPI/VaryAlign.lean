import EPI.VaryPolar

/-! A solution of the endpoint equations lifts along a marked sextic deformation, with the required specialization of both components of the velocity. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}


variable {F : H 3 K} {F' : H 3 L}

variable {u : FamilyMarks x} {v : Ten → K × K}

open EPI.Leading
variable {U : Fin 2 → K} {U' : Fin 2 → L}


theorem ChartPair.entries (t : ChartPair π x x') (b : Coeff π j j') :
    Entries π (LinearMap.toMatrix' (endpointsMap x j))
      (LinearMap.toMatrix' (endpointsMap x' j')) := by
  intro i k
  rw [LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply]
  apply t.ends b
  intro r
  by_cases d : r = k
  · subst r
    rw [Pi.single_eq_same,Pi.single_eq_same]
    exact Related.one π
  rw [Pi.single_eq_of_ne d,Pi.single_eq_of_ne d]
  exact Related.zero π

theorem Sextic.aligned (t : Sextic x j) (h : endpointsMap x j U = values x) :
    Aligned x (direction U j) := by
  refine ⟨velocity_one U t.order,?_,congrFun h 0,congrFun h 1⟩
  obtain ⟨G,l,b⟩ := lift_form (n:=6) (f:=j) (mem_sections.mp t.member).1
  rw [← b]
  exact direction_bound _ l

theorem align_lift [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) (t : ChartPair π (point e) x')
    (h : Coeff π (affine F) j') (b : Sextic x' j')
    (l : Aligned (point e) (direction U (affine F))) :
    ∃ U', (∀ i, Related π (U i) (U' i)) ∧ Aligned x' (direction U' j') := by
  let M := LinearMap.toMatrix' (endpointsMap (point e) (affine F))
  have m : IsUnit M := matrix_unit e z
  have d : M.det ≠ 0 := isUnit_iff_ne_zero.mp (M.isUnit_iff_isUnit_det.mp m)
  obtain ⟨u,r,k⟩ := (t.entries h).solve d t.values
  rw [LinearMap.toMatrix'_mulVec] at r
  have a : Torsion.answer M (values (point e)) = U := by
    apply Matrix.mulVec_injective_of_isUnit m
    rw [answer_spec d]
    exact ((LinearMap.toMatrix'_mulVec _ U).trans (endpoints_eq l)).symm
  rw [a] at k
  exact ⟨u,k,b.aligned r⟩

end
end EPI.Incidence.Coble.Deform
