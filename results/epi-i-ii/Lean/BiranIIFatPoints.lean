import BiranIIIdealOrder
import BiranIIChartJet

/-! Sections vanishing in actual powers of point ideals, compared with
    the initial filtration and the moving point equations. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A V U ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A)

def fatAt (u : U) (n : ℕ) : Submodule K V :=
  ((atPoint (ev u) ^ n).restrictScalars K).comap C

def fatAtMany (n : ι → ℕ) (x : ι → U) : Submodule K V :=
  ⨅ i, fatAt ev C (x i) (n i)

theorem mem_fatAtMany (n : ι → ℕ) (x : ι → U) (v : V) :
    v ∈ fatAtMany ev C n x ↔ ∀ i, C v ∈ atPoint (ev (x i)) ^ (n i) := by
  rw [fatAtMany,Submodule.mem_iInf]
  rfl

theorem flag_membership (F : ∀ j, V →ₗ[K] Layer K j) (n : ℕ) (v : V) :
    v ∈ orderFlag F n ↔ ∀ j, j < n → F j v = 0 := by
  induction n with
  | zero => simp [orderFlag]
  | succ n ih =>
    rw [orderFlag,Submodule.mem_inf,ih,mem_ker]
    constructor
    · rintro ⟨h,e⟩ j hj
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | l
      · exact e
      · exact h _ l
    · intro h
      exact ⟨fun j hj => h j (by omega),h n (by omega)⟩

variable [CharZero K] (T : Frame K A)

theorem flag_is_fat (u : U) (h : cotangentIdentity T (ev u)) (n : ℕ) :
    orderFlag (chartSymbol T ev C u) n = fatAt ev C u n := by
  ext v
  rw [flag_membership]
  exact (chart_ideal_iff T (ev u) h (C v) n).symm

theorem chart_ker_is_fat (h : ∀ u, cotangentIdentity T (ev u))
    (n : ι → ℕ) (x : ι → U) :
    ker (chartJets T ev C n x) = fatAtMany ev C n x := by
  ext v
  rw [mem_ker,mem_fatAtMany]
  constructor
  · intro e i
    apply (chart_ideal_iff T _ (h _) _ _).mpr
    intro j hj
    exact congrFun (congrFun e i) ⟨j,hj⟩
  · intro e
    funext i j
    exact (chart_ideal_iff T _ (h _) _ _).mp (e i) j.val j.isLt

end
end BiranII
