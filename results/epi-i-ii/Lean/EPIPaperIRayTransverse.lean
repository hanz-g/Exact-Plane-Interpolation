import EPIPaperIRayFibre

/-! At a multiple root use an auxiliary direction perpendicular to both K and L. It still pairs nontrivially with the null residual. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pencil
variable (F : Pencil V) {p : V × ℝ} {u w : V} {a t : ℝ}

def auxDir := F.Z + F.K - (F.J F.L (F.Z + F.K) / F.sq F.L) • F.L

theorem k_aux : F.J F.K F.auxDir = 0 := by
  simp [auxDir,F.perp,F.unit,F.canonical]

theorem l_aux (r : F.sq F.L ≠ 0) : F.J F.L F.auxDir = 0 := by
  rw [auxDir,map_sub,map_smul,smul_eq_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ r).symm

theorem u_aux (h : p ∈ F.source) (e : F.J F.L p.1 = 0) :
    F.J F.auxDir p.1 = F.J p.1 (F.line p.2) := by
  rw [F.sym F.auxDir,auxDir,line,map_sub,map_add,map_add,map_add,map_smul,map_smul,
    F.sym p.1 F.K,h.1,F.sym p.1 F.L,e]
  simp

def transverse : Pencil V := { F with L := F.auxDir, perp := F.k_aux }

def path (u : V) (t : ℝ) := u + t • F.L

def bent (u : V) (t : ℝ) :=
  F.path u t + F.transverse.delta u (F.path u t) • F.auxDir

theorem path_zero (u : V) : F.path u 0 = u := by simp [path]

theorem path_cont (u : V) : Continuous (F.path u) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem path_limit (u : V) : Tendsto (F.path u) (𝓝 0) (𝓝 u) := by
  simpa only [F.path_zero] using (F.path_cont u).tendsto 0

theorem bent_zero (h : F.sq u = 0) : F.bent u 0 = u := by
  rw [bent,path_zero,F.transverse.delta_at h,zero_smul,add_zero]

theorem bent_cont (h : F.sq u = 0) (b : F.J F.auxDir u ≠ 0) :
    ContinuousAt (F.bent u) 0 := by
  have d : ContinuousAt (F.transverse.delta u) (F.path u 0) := by
    rw [F.path_zero]
    exact (F.transverse.smooth_delta h b).continuousAt
  have c := (F.path_cont u).continuousAt (x:=0)
  exact c.add ((d.comp c).smul continuousAt_const)

theorem bent_null (h : F.sq u = 0) (b : F.J F.auxDir u ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), F.sq (F.bent u t) = 0 :=
  (F.path_limit u).eventually (F.transverse.correct_near h b)

theorem bent_perp (k : F.J F.K u = 0) (t : ℝ) : F.J F.K (F.bent u t) = 0 := by
  simp [bent,path,k,F.perp,F.k_aux]

theorem bent_dot (r : F.sq F.L ≠ 0) (e : F.J F.L u = 0) (t : ℝ) :
    F.J F.L (F.bent u t) = t * F.sq F.L := by
  simp [bent,path,e,F.l_aux r,sq]

end Pencil

end
end EPI.RayPair
