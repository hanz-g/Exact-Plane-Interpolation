import EPIEllipticTateLineIntrinsicRows

/-! The finite scalar test commutes with arbitrary field extensions. Tensor products occur only in this proof. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open PowerSeries LinearMap Scalar
open scoped TensorProduct Classical
variable {K S : Type*} [Field K] [Field S] [Algebra K S] {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module K V]


theorem translate_extend (S : Type*) [Field S] [Algebra K S]
    (F : V →ₗ[K] Rows K n) :
    (translate 1).comp (extendRows S F) =
      extendRows S ((translate 1).comp F) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul a x =>
    rw [comp_apply]
    have r : extendRows S F (a ⊗ₜ[K] x) =
        a • (fun i => PowerSeries.map (algebraMap K S) (F x i) : Rows S n) :=
      funext fun i => extendRows_tmul F a x i
    rw [r,map_smul,translate_map]
    exact funext fun i => (extendRows_tmul ((translate 1).comp F) a x i).symm

theorem extend_jets (S : Type*) [Field S] [Algebra K S]
    {F : V →ₗ[K] Rows K n} {u : ℕ → ℕ} (h : Function.Injective (jets u 1 F)) :
    Function.Injective (jets u 1 (extendRows S F)) := by
  rw [jets,translate_extend]
  exact extend_injective S h

def projected (S : Type*) [Field S] [Algebra K S] (v : Rows K n) : Rows S n :=
  fun i => PowerSeries.map (algebraMap K S) (v i)

theorem span_test {U : Submodule K (Rows K n)} {u : ℕ → ℕ}
    (h : Function.Injective (jets u 1 U.subtype)) {v : Rows S n}
    (y : v ∈ Submodule.span S (projected S '' (U : Set (Rows K n)))) (t : test X 1 u v) :
    v = 0 := by
  have a : Submodule.span S (projected S '' (U : Set (Rows K n))) ≤
      LinearMap.range (extendRows S U.subtype) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨(1:S) ⊗ₜ[K] (⟨w,hw⟩ : U),?_⟩
    funext i
    rw [extendRows_tmul,one_smul]
    rfl
  obtain ⟨w,rfl⟩ := a y
  have z : w = 0 := extend_jets S h (by
    rw [map_zero]
    exact mem_ker.mp ((mem_jets _ _ _ _).mpr t))
  rw [z,map_zero]

end
end EPI.Elliptic.TateLine
