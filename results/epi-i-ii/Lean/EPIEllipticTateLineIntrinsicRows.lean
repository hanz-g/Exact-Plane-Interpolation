import EPIEllipticTateLineSectionSpace

/-! Assemble the scalar rows using the projection to each degree-N theta space. A test on coefficient sequences gives injectivity on this subspace of series. -/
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


def intrinsic (q p a : Kˣ) (n N : ℕ) : Submodule K (Rows K n) :=
  Submodule.pi Set.univ (fun i => germs q p (a⁻¹*p^i.val) N)

omit [T2Space K] in
theorem intrinsic_mem : T ∈ intrinsic q p a n N ↔
    ∀ i, ∃ f, ScalarSection q p (a⁻¹*p^i.val) N f (T i) := by
  constructor
  · intro h i
    exact h i (Set.mem_univ _)
  exact fun h i _ => h i

theorem ScalarKernel.injective (b : ScalarKernel q p a n N s) :
    Function.Injective (jets (weights n s) 1 (intrinsic q p a n N).subtype) := by
  rw [← ker_eq_bot,ker_eq_bot']
  intro z e
  have u := (mem_jets _ _ _ _).mp (mem_ker.mpr e)
  choose W h using intrinsic_mem.mp z.property
  have k := b W z.val h u
  exact Subtype.ext (funext fun i => (h i).null (congrFun k i))

omit [Algebra K S] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] [CharZero K] in
theorem translate_map (v : Rows K n) (φ : K →+* S) :
    translate 1 (n:=n) (fun i => PowerSeries.map φ (v i)) =
      fun i => PowerSeries.map φ (translate 1 v i) := by
  funext i
  change EPI.Incidence.Coble.TwoWeights.shift 1 (-1) _ i =
    PowerSeries.map φ (EPI.Incidence.Coble.TwoWeights.shift 1 (-1) v i)
  rw [EPI.Incidence.Coble.TwoWeights.map_shift,map_neg,map_one]
  rfl

end
end EPI.Elliptic.TateLine
