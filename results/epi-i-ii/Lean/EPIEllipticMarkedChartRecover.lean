import EPIEllipticMarkedChartRigid

/-! Eleven coefficients of the flex net recover all degree-six germs over a common field. No assumption about the higher coefficients of the parameter is required. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}
variable {C D : Submodule S (PowerSeries S)}

def Recovered (U V : Submodule S (PowerSeries S)) (σ : PowerSeries S ≃ₐ[S] PowerSeries S)
    (t : PowerSeries S) : Prop :=
  ∀ b ∈ V, ∃ a, Pair U V a b ∧ σ a = t*b

theorem Flex.recover (f : Flex A B) (m : A*A ≤ U) (n : B*B ≤ V) (r : finrank S V = 6)
    (l : U*A ≤ C) (q : V*B ≤ D) (h : finrank S D = 9) (p : SeparatedAt C) :
    ∃ (σ : PowerSeries S ≃ₐ[S] PowerSeries S) (t : (PowerSeries S)ˣ),
      Recovered U V σ t.val := by
  obtain ⟨σ,t,g,k⟩ := align f.base f.tangent f.o f.i
  have z := f.exact g k ((mul_le_mul_left m A).trans l) ((mul_le_mul_left n B).trans q) h p
  have w := f.squares g k z m n r
  refine ⟨σ,t*t,fun b hb => ?_⟩
  obtain ⟨a,j,y⟩ : b ∈ liftSpace U V σ (t.val*t.val) 0 := by rw [w];exact hb
  exact ⟨a,j,sub_eq_zero.mp (zero_dvd_iff.mp y)⟩

end
end EPI.Elliptic.MarkedChart
