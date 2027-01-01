import EPI.ConicProjection

/-! The polar witness of §8 for both odd diagrams. This is the given
compressed derivative with the original input and output coefficients. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter Conic EPI.Polar
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  [DecidableEq I]
  (i : Odd q) {s : K} (w : Model (q i.val) s)

variable [CharZero K]

include w in
theorem polar_model : PolarAt C q F i s := by
  obtain ⟨v,hv,b,e⟩ := w.expansion (F i.val) i.property.2
  refine ⟨conicPath q i w,fun j t => embed C q F i (v j t),
    fun j _ => jet (inputCoeff C q F i) s (j.castLE (cap_in q i)),?_,?_,?_⟩
  · refine ⟨fun j => Nat.sub_pos_of_lt j.isLt,
      fun j c => ((hv j).map (embed C q F i)).test c,
      fun _ _ => regular_const _,?_⟩
    intro c x
    obtain ⟨r,hr,a⟩ := e x.val (restriction C q F i x)
      (((central C q F x.val).mp x.property).2 i.val) (restriction_value C q F i x)
    refine ⟨_,(hr.map (embed C q F i)).test c,?_⟩
    filter_upwards [a] with t ht
    rw [conic_contribution,ht]
    simp only [map_add,map_sum,map_smul,smul_eq_mul]
    apply congrArg (· + _)
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    exact congrArg (fun z : K => c (embed C q F i (v j t)) *
      ((t^(capacity q i-j.val))⁻¹ * z)) (lifted_input C q F i (s:=s) j x)
  · exact fun _ => ⟨1,(one_smul _ _).symm⟩
  · intro j
    obtain ⟨u,hu⟩ := b j
    refine ⟨u,?_⟩
    change embed C q F i (v j 0) = _
    rw [hu,Units.smul_def,map_smul,embedded_output]
    rfl

theorem polar_directions : ∀ᶠ s in cofinite, PolarAt C q F i s := by
  filter_upwards [models (q i.val) i.property.1 i.property.2] with s hs
  exact polar_model C q F i hs.some

end Cluster

end
end EPI.Quartet
