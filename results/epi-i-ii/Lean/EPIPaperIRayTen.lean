import EPIPaperIRayPlane

/-! Paper I, 4.4 on the ten-point plane, with the future component and strictly positive output weights. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Plane

def sector (R : Pair Classes) : Set (Classes × ℝ) :=
  {z | 0 < z.1.1 ∧ R.forward z ∈ positive}

theorem admissible {R : Pair Classes} {x : Classes × ℝ}
    (h : R.Valid x) (f : 0 < x.1.1) (d : R.raw x.1 x.2 ∈ positive) :
    sector R ∈ 𝓝 (R.ray x) ∧ positive ∈ 𝓝 (R.forward x) := by
  have b : 0 < (R.ray x).1.1 := mul_pos (inv_pos.mpr h.slow) f
  have o := inv_pos.mpr (R.size_pos h.toGood)
  have z : R.forward x ∈ positive :=
    ⟨mul_pos o d.1,fun i => mul_pos o (d.2 i)⟩
  have p := open_positive.mem_nhds z
  have c := (R.forward_smooth (R.section_of_valid h).1.toGood).continuousAt.tendsto
  rw [show R.forward (R.ray x) = R.forward x from R.forward_scale x (inv_pos.mpr h.slow)] at c
  have a : Continuous (fun y : Classes × ℝ => y.1.1) :=
    continuous_fst.comp continuous_fst
  exact ⟨inter_mem (continuousAt_const.eventually_lt a.continuousAt b) (c p),p⟩

theorem ten_point {C B U : Classes} {t : ℝ} (s : 0 < dot K C) (f : 0 < dot K B)
    (future : 0 < U.1) (u : dot K U = 0) (n : dot U U = 0)
    (τ : 0 < t) (c : 0 < dot U C) (b : 0 < dot U B)
    (e : dot (C + t • B) (C + t • B) < 0)
    (d : (pair C B s f).raw U t ∈ positive) :
    let R := pair C B s f
    let x := R.ray (U,t)
    (R.OnSector (sector R) positive x ↔ dot K B * dot U C - dot K C * dot U B ≠ 0) ∧
    ((∃ N ∈ 𝓝 x, Set.InjOn R.forward ((R.sectionSet ∩ sector R) ∩ N)) ↔
      dot K B * dot U C - dot K C * dot U B ≠ 0) := by
  let R := pair C B s f
  have h : R.Valid (U,t) := ⟨⟨τ,c,b,e⟩,u,n⟩
  have v := admissible h future d
  exact R.on_sector_iff h v.1 v.2

end Plane

end
end EPI.RayPair
