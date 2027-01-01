import EPI.EvenMaximum

/-! Factor the constant term of a simultaneous collision through the
raw graded layers before quotienting. This allows adding free columns. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap SplitPencil
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

abbrev Jets (K : Type*) [Field K] := ∀ j, Layer K j
abbrev Stacked := ∀ i, Rows (q i).jets (q i).v.cutoff

def trim (o : Cluster K) : Jets K →ₗ[K] Rows o.jets o.v.cutoff :=
  LinearMap.pi fun j => (symbolKernel o.jets j.val).mkQ.comp (proj j.val)

def collect : (I → Jets K) →ₗ[K] Stacked q :=
  LinearMap.pi fun i => (trim (q i)).comp (proj i)

theorem zero_term (x : V) :
    T C q F 0 x = (C x,collect q fun i j => F i j x) := by
  apply Prod.ext
  · rfl
  funext i j
  change ((q i).block (F i)).matrix 0 x j = _
  rw [Center.matrix,Scale.constant]
  exact ((q i).block (F i)).basis.central_apply (F i) (q i).v.cutoff x j

def extraLayer (o : Cluster K) : o.Insert →ₗ[K] Jets K :=
  (single K (Layer K) (o.v.l-1)).comp ((layerCoeff K _).comp o.sourceForm)

theorem trim_extra (o : Cluster K) (x : o.Insert) :
    trim o (extraLayer o x) = o.placed x := by
  funext j
  by_cases e : j = o.label
  · subst j
    rw [placed_value]
    simp only [trim,pi_apply,comp_apply,proj_apply,extraLayer,single_apply,label,
      Pi.single_eq_same]
    rfl
  · have h : j.val ≠ o.v.l-1 := fun a => e (Fin.ext a)
    rw [placed_other o x j e]
    simp [trim,extraLayer,h]

variable [DecidableEq I]

theorem collect_extra (i : Odd q) (z : (q i.val).Insert) :
    collect q (Pi.single i.val (M:=fun _ => Jets K) ((q i.val).extraLayer z)) =
      (insertion q U i z).2 := by
  funext j
  by_cases e : j = i.val
  · subst j
    simp [collect,insertion,trim_extra]
  · simp [collect,insertion,e]

end Cluster

end
end EPI.Quartet
