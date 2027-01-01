import EPIPaperIPropositionFourOne
import EPIPaperIOrdinarySections

/-! Both dimensions of I (4.5) on the marked blowup itself. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}

open Module AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
variable {K : Type*} [Field K] {v : Ten → K × K} {Q : Div}

def ExactOnBlowup (v : Ten → K × K) (Q : Div) : Prop :=
  Nonnegative Q ∧ (finrank K Γ(Hartogs.strict v Q,⊤) : ℤ) = max 0 (euler Q)

theorem Correct.on_blowup (h : Correct v Q) (e : Function.Injective v)
    (g : Nonnegative Q) : ExactOnBlowup v Q := by
  refine ⟨g,?_⟩
  rw [(Hartogs.planeEquiv e Q).finrank_eq]
  exact h


variable {ι : Type*} {l : Filter ι} {q : ι → Div} {m : ι → ℝ}
  {d : ℝ} {w : Ten → ℝ} {a : ι → ℤ} {u : ℝ}


theorem Along.blowup [IsAlgClosed K] (h : Along l q m r (fun _ => 1)) (s : SurfaceTest v) :
    ∃ (p : ι → Powers) (z : ι → ℚ), Limits l q m p z ∧
      ∀ᶠ i in l, Ready v (q i) (p i) (z i) ∧
        ExactOnBlowup v (residual (q i) (p i)-fast) ∧
        ExactOnBlowup v (residual (q i) (p i)-slow) := by
  refine ⟨_,_,h.limits,?_⟩
  have t := h.residual_limit h.powers
  filter_upwards [h.ready s,(t.fixed fast).size,(t.fixed slow).size] with i b x y
  exact ⟨b,b.actual.1.on_blowup s.marks x.1,b.actual.2.on_blowup s.marks y.1⟩

end
end EPI.Mixed
