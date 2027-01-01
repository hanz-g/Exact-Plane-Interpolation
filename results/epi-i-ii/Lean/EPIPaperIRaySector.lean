import EPIPaperIRayPair

/-! Restriction to arbitrary open sign conditions on the residual and on the output does not alter the inverse criterion. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pair
variable (R : Pair V) {p x : V × ℝ} {u : V} {a t : ℝ}

def OnSector (S : Set (V × ℝ)) (T : Set V) (x : V × ℝ) : Prop :=
  ∃ G : V → V × ℝ, ContDiffAt ℝ ∞ G (R.forward x) ∧
    (∀ᶠ q in 𝓝 x, q ∈ R.sectionSet ∩ S → G (R.forward q) = q) ∧
    ∀ᶠ y in 𝓝 (R.forward x), y ∈ R.pencil.target ∩ T →
      G y ∈ R.sectionSet ∩ S ∧ R.forward (G y) = y

theorem restrict_inverse (h : x ∈ R.sectionSet) {S : Set (V × ℝ)} {T : Set V}
    (s : S ∈ 𝓝 x) (t : T ∈ 𝓝 (R.forward x)) :
    R.OnSector S T x ↔ R.SmoothLocal x := by
  constructor
  · rintro ⟨G,a,b,c⟩
    refine ⟨G,a,?_,?_⟩
    · filter_upwards [s,b] with q e z
      exact fun m => z ⟨m,e⟩
    filter_upwards [t,c] with y e z
    exact fun m => ⟨(z ⟨m,e⟩).1.1,(z ⟨m,e⟩).2⟩
  rintro ⟨G,a,b,c⟩
  have z := a.continuousAt.tendsto
  rw [b.self_of_nhds h] at z
  refine ⟨G,a,?_,?_⟩
  · filter_upwards [b] with q f
    exact fun m => f m.1
  filter_upwards [c,z s] with y f e
  exact fun m => ⟨⟨(f m.1).1,e⟩,(f m.1).2⟩

theorem restrict_injective {S : Set (V × ℝ)} (s : S ∈ 𝓝 x) :
    (∃ U ∈ 𝓝 x, Set.InjOn R.forward ((R.sectionSet ∩ S) ∩ U)) ↔ R.OneToOne x := by
  constructor
  · rintro ⟨U,u,j⟩
    exact ⟨S ∩ U,inter_mem s u,by rwa [← Set.inter_assoc]⟩
  rintro ⟨U,u,j⟩
  refine ⟨U,u,?_⟩
  apply j.mono
  intro y e
  exact ⟨e.1.1,e.2⟩

theorem on_sector_iff (h : R.Valid x) {S : Set (V × ℝ)} {T : Set V}
    (s : S ∈ 𝓝 (R.ray x)) (t : T ∈ 𝓝 (R.forward x)) :
    (R.OnSector S T (R.ray x) ↔ R.κ * R.J x.1 R.C - R.k * R.J x.1 R.B ≠ 0) ∧
    ((∃ U ∈ 𝓝 (R.ray x), Set.InjOn R.forward ((R.sectionSet ∩ S) ∩ U)) ↔
      R.κ * R.J x.1 R.C - R.k * R.J x.1 R.B ≠ 0) := by
  have a : T ∈ 𝓝 (R.forward (R.ray x)) := by
    rw [show R.forward (R.ray x) = R.forward x from R.forward_scale x (inv_pos.mpr h.slow)]
    exact t
  rw [R.restrict_inverse (R.section_of_valid h) s a,R.restrict_injective s]
  exact R.pair_criterion h

end Pair

end
end EPI.RayPair
