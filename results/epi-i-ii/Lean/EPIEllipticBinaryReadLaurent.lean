import EPIEllipticBinaryEliminate

/-! A Laurent coefficient detects only finitely many summands. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

def readCoeff (K : Type*) [Field K] (d : ℤ) : LaurentSeries K →+ K where
  toFun y := y.coeff d
  map_zero' := HahnSeries.coeff_zero
  map_add' _ _ := HahnSeries.coeff_add

theorem read_continuous (r : ℤ) : Continuous (readCoeff K r) :=
  (LaurentSeries.uniformContinuous_coeff r).continuous

theorem discrete_moments [CharZero K] (N : ℤ) (u : ℤ → K)
    (z : ∀ k : ℕ, HasSum (fun i : ℤ => ((i+N:ℤ):K)^k * u i) 0) (d : ℤ) :
    u d = 0 := by
  have p := (z 0).summable.tendsto_cofinite_zero.eventually
    (show ∀ᶠ x : K in 𝓝 (0:K), x = 0 by simp)
  simp only [pow_zero,one_mul] at p
  have t : {i | u i ≠ 0}.Finite := p
  apply eliminate N d (t.toFinset.erase d) (Finset.notMem_erase _ _) u _ z
  intro i e a
  by_contra h
  exact a (Finset.mem_erase.mpr ⟨e,t.mem_toFinset.mpr h⟩)

end
end EPI.Elliptic.Binary
