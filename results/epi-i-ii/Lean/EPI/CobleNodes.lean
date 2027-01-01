import EPI.CobleInjection

/-! Order the nodes of the actual marked configuration by their residue coordinates and record the common affine chart. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

open Image

def ordered : Fin 10 → Node := ![none,some 8,some 1,some 2,some 6,some 4,some 5,some 7,some 0,some 3]

theorem reordered : Function.Bijective ordered := by
  have h : ∀ i j, ordered i = ordered j → i = j := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card ordered).mpr
    ⟨fun _ _ => h _ _,by decide⟩

def pointTerms : Node → Fin 3 → E
  | none => ![v 0,0,0]
  | some i => ![X (left i),Y (left i),Z (left i)]

def terms (i : Fin 10) (j : Fin 3) := pointTerms (ordered i) j

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

def pointOn (x : Point R) (i : Fin 10) (j : Fin 3) := Term.atPoint x (terms i j)

theorem actual_node (x : Point K) (i : Fin 10) :
    pointOn x i = mark x (ordered i) := by
  unfold pointOn terms
  cases ordered i with
  | none =>
    change _ = triple x 0 1
    rw [(endpoints x).1]
    funext j
    fin_cases j <;> simp [pointTerms,v,Term.atPoint]
  | some n =>
    change _ = onLine x (Term.atPoint x (left n))
    rw [evaluate]
    funext j
    fin_cases j <;> rfl

theorem point_map (f : R →+* S) (x : Point R) (i : Fin 10) (j : Fin 3) :
    f (pointOn x i j) = pointOn (f ∘ x) i j := Term.map _ _ _

theorem chart_test (i : Fin 10) : good (terms i 0) := by
  exact all_ok (P:=fun i => good (terms i 0)) (by decide +kernel) i

theorem unit (i : Fin 10) : IsUnit (pointOn solution i 0) := good_unit (chart_test i)

theorem chart (e : FieldOfDefinition →+* K) (i : Fin 10) :
    pointOn (point e) i 0 ≠ 0 := persists e (chart_test i)

def site (x : Point K) (i : Fin 10) :=
  (pointOn x i 1 / pointOn x i 0,pointOn x i 2 / pointOn x i 0)

def integralSite (i : Fin 10) : O × O :=
  (pointOn solution i 1 * (↑(unit i).unit⁻¹ : O),
   pointOn solution i 2 * (↑(unit i).unit⁻¹ : O))

theorem integral_eq (i : Fin 10) :
    (integralSite i).1 * pointOn solution i 0 = pointOn solution i 1 ∧
    (integralSite i).2 * pointOn solution i 0 = pointOn solution i 2 := by
  have h : (↑(unit i).unit⁻¹ : O) * pointOn solution i 0 = 1 := (unit i).unit.inv_mul
  simp [integralSite,mul_assoc,h]

end
end EPI.Incidence.Coble
