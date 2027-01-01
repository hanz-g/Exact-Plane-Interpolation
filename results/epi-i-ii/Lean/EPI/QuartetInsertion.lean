import EPI.QuartetRestriction

/-! The actual insertion row in the quotient coordinates of the normalized matrix. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap
namespace Cluster

def label (q : Cluster K) : Fin q.v.cutoff :=
  ⟨q.v.l-1,by unfold Diagram.cutoff;omega⟩

abbrev Insert (q : Cluster K) := forms K (q.v.core.h-4)
def phi (q : Cluster K) := q.v.D q.a q.b q.c q.d

def sourceForm (q : Cluster K) : q.Insert →ₗ[K] R K :=
  (LinearMap.mulLeft K (q.fixed*q.phi)).comp q.Insert.subtype

theorem source_mem (q : Cluster K) (hq : 4 ≤ q.v.core.h) (z : q.Insert) :
    q.sourceForm z ∈ forms K (q.v.l-1) :=
  q.v.insert_le q.a q.b q.c q.d hq ⟨z.val,z.property,rfl⟩

def row (q : Cluster K) : q.Insert →ₗ[K] Row q.jets q.label.val :=
  (symbolKernel q.jets (q.v.l-1)).mkQ.comp ((layerCoeff K (q.v.l-1)).comp q.sourceForm)

theorem row_injective (q : Cluster K) (hq : 4 ≤ q.v.core.h) : Function.Injective q.row := by
  apply ker_eq_bot.mp
  rw [ker_eq_bot']
  intro z hz
  have e : layerCoeff K (q.v.l-1) (q.sourceForm z) ∈ symbolKernel q.jets (q.v.l-1) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact hz
  have h := (kernel_form q.v.w (sites q.a q.b q.c q.d) _).mp e
  have hlt : q.v.l-1 < q.v.l := by unfold Diagram.l;omega
  rw [form_of_coeff (q.source_mem hq z),q.v.lower_symbol q.general hlt,Submodule.mem_bot] at h
  apply Subtype.ext
  apply mul_left_cancel₀ (mul_ne_zero q.fixed_ne (q.v.D_ne q.general))
  exact h.trans (mul_zero _).symm

def placed (q : Cluster K) : q.Insert →ₗ[K] Rows q.jets q.v.cutoff :=
  (single K (fun i : Fin q.v.cutoff => Row q.jets i.val) q.label).comp q.row

theorem placed_value (q : Cluster K) (z : q.Insert) : q.placed z q.label = q.row z := by
  simp [placed]

theorem placed_other (q : Cluster K) (z : q.Insert) (i : Fin q.v.cutoff) (hi : i ≠ q.label) :
    q.placed z i = 0 := by
  simp [placed,hi]

variable {I U : Type*} [DecidableEq I] [AddCommGroup U] [Module K U]
  (q : I → Cluster K)

def insertion (U : Type*) [AddCommGroup U] [Module K U] (i : Odd q) :
    (q i.val).Insert →ₗ[K] Output q U :=
  (inr K U _).comp ((single K (fun j => Rows (q j).jets (q j).v.cutoff) i.val).comp
    (q i.val).placed)

theorem insertion_value (i : Odd q) (z : (q i.val).Insert) :
    (insertion q U i z).2 i.val (q i.val).label = (q i.val).row z := by
  simp [insertion,placed_value]

theorem injection (i : Odd q) : Function.Injective (insertion q U i) := by
  intro x y e
  apply (q i.val).row_injective i.property.2
  rw [← insertion_value (U:=U) q i x,← insertion_value (U:=U) q i y,e]

end Cluster

end
end EPI.Quartet
