import EPI.RotationMidpoint

/-! Nine intervals and blocks of at most 21. The endpoint bounds are computed by the kernel from the midpoints alone. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
namespace ShortGrid

def minor (k : ℕ) (s : ℤ) := ok k 399000 400000 s && ok k 400000 412000 s

def major (k : ℕ) (s : ℤ) :=
  ok k 412000 419000 s && ok k 419000 428580 s &&
  ok k 428580 440000 s && ok k 440000 444500 s &&
  ok k 444500 454000 s && ok k 454000 462000 s && ok k 462000 463000 s

variable {k : ℕ} {s : ℤ}

theorem small (h : minor k s = true) : Band k 399000 412000 s := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact join (band a) (band b)

theorem big (h : major k s = true) : Band k 412000 463000 s := by
  simp only [major,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := h
  exact join (join (join (join (join (join (band a) (band b)) (band c))
    (band d)) (band e)) (band f)) (band g)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem two : Band 2 399000 463000 (-740) := band (by decide +kernel)
theorem three : Band 3 399000 412000 (-740) := small (by decide +kernel)
theorem four : Band 4 399000 412000 (-740) := small (by decide +kernel)
theorem five : Band 5 399000 412000 0 := small (by decide +kernel)
theorem ten : Band 10 399000 412000 600 := small (by decide +kernel)

theorem short (k : ℕ) (a : 12 ≤ k) (b : k ≤ 15) : Band k 412000 463000 430 := by
  apply big
  interval_cases k <;> decide +kernel

theorem full (k : ℕ) (a : 16 ≤ k) (b : k ≤ 20) : Band k 412000 463000 845 := by
  apply big
  interval_cases k <;> decide +kernel

theorem last : Band 21 412000 463000 1600 := big (by decide +kernel)

end ShortGrid

end
end EPI.Moment.Rotation
