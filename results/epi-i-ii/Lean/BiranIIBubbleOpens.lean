import BiranIIBubbleCharts
import BiranIIRefinedBubble

/-! The two parent opens in the inner Čech test use genuinely
    simultaneous weighted charts and ordinary projective stalks. -/
namespace BiranII
open LinearMap
noncomputable section
universe u
variable {K : Type u} [Field K] [CharZero K] [Uncountable K] [IsAlgClosed K]
    {ι : Type*} [Fintype ι] [Nonempty ι] (L : Type*) [Field L] [Algebra K L]
    [Algebra (planeRing K) L] [IsScalarTower K (planeRing K) L] [IsFractionRing (planeRing K) L]
    (n : ι → ℕ) (q : ι → K × K) (d : ℕ)

def bubbleA : Submodule K L := legSections (isolatedChart (affineEvaluation ∘ q) n)

def bubbleB : Submodule K L where
  carrier := {z | awayFromFibres q d z}
  zero_mem' := (fibre_complement q d (0 : L)).mpr ((towards_iff d _).mpr (zero_mem _))
  add_mem' := by
    intro z w hz hw
    exact (fibre_complement q d _).mpr ((towards_iff d _).mpr
      (add_mem ((towards_iff d _).mp ((fibre_complement q d _).mp hz))
        ((towards_iff d _).mp ((fibre_complement q d _).mp hw))))
  smul_mem' := by
    intro c z hz
    exact (fibre_complement q d _).mpr ((towards_iff d _).mpr
      (Submodule.smul_mem _ c ((towards_iff d _).mp ((fibre_complement q d _).mp hz))))

omit [Nonempty ι] in
theorem bubble_b :
    bubbleB L q d = (atInfinity K d).map (toPlaneField K L) :=
  Submodule.ext fun z => (fibre_complement q d z).trans (towards_iff d z)

theorem physical_global (hq : Function.Injective q) :
    bubbleA L n q ⊓ bubbleB L q d = bubbleGlobal L n q d := by
  rw [bubbleA,bubble_charts n q hq,bubble_b]
  rfl

def bubbleAB : Submodule K L where
  carrier := {z | regularOutside q z}
  zero_mem' := (hartogs_plane q (0 : L)).mpr (zero_mem _)
  add_mem' := fun {z w} hz hw => (hartogs_plane q (z+w)).mpr
    (add_mem ((hartogs_plane q z).mp hz) ((hartogs_plane q w).mp hw))
  smul_mem' := fun c z hz => (hartogs_plane q _).mpr
    (Submodule.smul_mem _ c ((hartogs_plane q z).mp hz))

omit [Nonempty ι] [CharZero K] in
theorem bubble_ab : bubbleAB L q = range (toPlaneField K L) := Submodule.ext (hartogs_plane q)

theorem bubble_hone {τ : Type*} [Nonempty τ] (hq : Function.Injective q)
    (R : τ → CoefficientChart K L) (S : τ → Set (Submodule K L))
    (σ : τ → Bool) (W : Bool → τ → Submodule K L)
    (e : restrictionCover (pairMembers (bubbleA L n q) (bubbleB L q d))
      (crossMembers (bubbleAB L q)) R S σ W)
    (h : Subsingleton (cechHOne R S)) : Subsingleton (bubbleFirst L n q d) := by
  rw [bubbleA,bubble_charts n q hq,bubble_b,bubble_ab] at e
  exact refined_bubble L n q d R S σ W e h

end
end BiranII
