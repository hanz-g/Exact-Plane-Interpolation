import EPIEllipticTateLineScalarSequences
import EPIEllipticFaithfulRectangle
import EPIEllipticScalarCounts

/-! An intrinsic space of scalar germs from the coefficient recursion. No analytic structure on a field extension enters this definition. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open PowerSeries Homogeneous
variable {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    {q a b c p : Kˣ} {d n N : ℕ} {s : ℕ → ℤ}
local notation "P₁" => PowerSeries (PowerSeries K)
variable {x y : P₁} {A W : Fin (n+1) → ℤ → K}
    {T V : Fin (n+1) → PowerSeries K}

open LinearMap Scalar
open scoped TensorProduct
variable [IsTopologicalRing K] [T2Space K]
    {S : Type*} [Field S] [Algebra K S]
    {f g : ℤ → K} {U Z : PowerSeries K}


omit [IsTopologicalRing K] [T2Space K] in
theorem section_zero (q p c : Kˣ) (N : ℕ) : ScalarSection q p c N 0 0 := by
  refine ⟨fun j => by simp,fun k => ?_⟩
  simp

omit [T2Space K] in
theorem ScalarSection.plus (v : ScalarSection q p c N f U) (w : ScalarSection q p c N g Z) :
    ScalarSection q p c N (f+g) (U+Z) := by
  constructor
  · intro j
    rw [Pi.add_apply,Pi.add_apply,v.1 j,w.1 j,mul_add]
  intro k
  rw [map_add]
  exact ((v.2 k).add (w.2 k)).congr_fun (fun j => by
    simp only [Pi.add_apply,add_mul,mul_add])

omit [T2Space K] in
theorem ScalarSection.scale (v : ScalarSection q p c N f U) (r : K) :
    ScalarSection q p c N (r • f) (r • U) := by
  constructor
  · intro j
    rw [Pi.smul_apply,Pi.smul_apply,v.1 j,smul_eq_mul,smul_eq_mul]
    ring
  intro k
  rw [coeff_smul,smul_eq_mul]
  exact ((v.2 k).mul_left r).congr_fun (fun j => by
    simp only [Pi.smul_apply,smul_eq_mul]
    ring)

omit [IsTopologicalRing K] in
theorem ScalarSection.null (v : ScalarSection q p c N f U) (e : f = 0) : U = 0 := by
  subst f
  exact PowerSeries.ext fun k => (v.2 k).unique ((section_zero q p c N).2 k)

def germs (q p c : Kˣ) (N : ℕ) : Submodule K (PowerSeries K) where
  carrier := {U | ∃ f, ScalarSection q p c N f U}
  zero_mem' := ⟨0,section_zero _ _ _ _⟩
  add_mem' := by
    rintro _ _ ⟨f,v⟩ ⟨g,w⟩
    exact ⟨f+g,v.plus w⟩
  smul_mem' := by
    rintro r _ ⟨f,v⟩
    exact ⟨r • f,v.scale r⟩

end
end EPI.Elliptic.TateLine
