import EPIMixedTwoResiduals
import EPI.SeamLocalDiskResult

/-! I, Proposition 4.1 on the given smoothed Coble configuration for any sequence of directions converging to N. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}

open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Image hiding U
open EPIOneMarkedRees

variable {K : Type*} [Field K] {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {b : Fin 2 → Geometric K} {Zg : FastContacts.Family e v f}

theorem on_surface [CharZero K] [IsAlgClosed K] (t : LocalModel e v f s b Zg) : SurfaceTest v :=
  ⟨t.rigid.1.marks.inj (sites_injective e),t.rigid.1.strict_bound,t.rigid.1.exclude⟩

variable {ι : Type*} {l : Filter ι} {q : ι → Div} {m : ι → ℝ}
  {d : ℝ} {w : Ten → ℝ} {a : ι → ℤ} {u : ℝ}

structure Limits {ι : Type*} (l : Filter ι) (q : ι → Div) (m : ι → ℝ)
    (p : ι → Powers) (z : ι → ℚ) : Prop extends Near l p m where
  ratio : Tendsto (fun i => (p i).ratio) l (𝓝 U)
  speed : Tendsto (fun i => (z i:ℝ)) l (𝓝 EPI.Tail.Z)
  nominal : Tendsto (fun i => (numbers (q i)).nominal (p i) (z i)) l (𝓝 0.776)
  fast : Tendsto (fun i =>
    (fastLoss (q i) (p i).a (floorSum (p i).b (z i)):ℝ)/(p i).a)
    l (𝓝 (1+EPI.Tail.Z*U^2/2-(1-EPI.Tail.Z)*U/2-0.776))

theorem Along.limits (h : Along l q m r (fun _ => 1)) :
    Limits l q m (fun i => select (q i) (m i)) (fun i => speed (q i) (m i)) := by
  have p := h.powers
  refine ⟨p,p.ratio,h.data.velocity p,p.nominal (numbers ∘ q),?_⟩
  rw [← share_eq]
  exact h.data.fast_limit p

theorem proposition_four_one [CharZero K] [IsAlgClosed K] (t : LocalModel e v f s b Zg)
    (h : Along l q m r (fun _ => 1)) :
    ∃ (p : ι → Powers) (z : ι → ℚ), Limits l q m p z ∧
      ∀ᶠ i in l, Ready v (q i) (p i) (z i) :=
  ⟨_,_,h.limits,h.ready (on_surface t)⟩

end
end EPI.Mixed
