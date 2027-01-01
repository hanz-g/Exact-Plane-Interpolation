import EPIEllipticCheckedTruncation

/-! For a discrete coefficient field the convergence criterion is finite support at every precision. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
local instance discreteK : UniformSpace K := ⊥
local instance discreteK' : DiscreteUniformity K := ⟨rfl⟩
variable {ι κ : Type*} {u : ι → PowerSeries K} {v : κ → PowerSeries K}


def Decay (u : ι → PowerSeries K) : Prop :=
  ∀ r : ℕ, {i | ¬ X ^ r ∣ u i}.Finite

theorem Decay.summable (a : Decay u) : Summable u := by
  rw [WithPiTopology.summable_iff_summable_coeff]
  intro d
  apply summable_of_ne_finset_zero (s := (a (d+1)).toFinset)
  intro i e
  have t : X ^ (d+1) ∣ u i := by simpa using e
  exact X_pow_dvd_iff.mp t d (by omega)

theorem decay (a : Summable u) : Decay u := by
  rw [WithPiTopology.summable_iff_summable_coeff] at a
  intro r
  have h (d : ℕ) : ∀ᶠ i in cofinite, coeff d (u i) = 0 :=
    (a d).tendsto_cofinite_zero.eventually (show ∀ᶠ x : K in 𝓝 (0:K), x = 0 by simp)
  have t : ∀ᶠ i in cofinite, X^r ∣ u i := by
    filter_upwards [eventually_all_finset (Finset.range r) |>.mpr (fun d _ => h d)] with i l
    exact X_pow_dvd_iff.mpr (fun d e => l d (Finset.mem_range.mpr e))
  exact t

theorem Decay.weigh (a : Decay u) (f : ι → PowerSeries K) :
    Decay (fun i => u i * f i) := by
  intro r
  exact (a r).subset fun i b e => b (dvd_mul_of_dvd_left e _)

theorem Decay.prod (a : Decay u) (b : Decay v) :
    Decay (fun p : ι × κ => u p.1 * v p.2) := by
  intro r
  exact ((a r).prod (b r)).subset fun i e =>
    ⟨fun h => e (dvd_mul_of_dvd_left h _),fun h => e (dvd_mul_of_dvd_right h _)⟩

end
end EPI.Elliptic.Binary
