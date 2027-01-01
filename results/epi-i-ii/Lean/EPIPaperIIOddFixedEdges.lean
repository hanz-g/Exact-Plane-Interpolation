import EPIPaperIIOddBudget
import EPI.DirectionsGluing

/-! The expansion with the actual path retained. Even when a fixed edge has exponent zero, its marked direction is unchanged. -/
namespace EPI.Quartet.Cluster
noncomputable section
set_option autoImplicit false
open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter Module BiranII
variable {K V U I : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  [DecidableEq I] [CharZero K]

open EPI.Quartet.Conic EPI.Polar
variable {o : Cluster K} {s : K}

def Retains (m : Motion o) : Prop :=
  ∃ p x y z, Directions o.v p x y z o.a o.b o.c o.d ∧
    Directions o.v p x y z m.a m.b m.c m.d

omit [CharZero K] in
theorem model_retains (w : Model o s) (t : K) : Retains (w.motion t) := by
  refine ⟨s,w.x,w.y,w.z,w.orig,?_⟩
  unfold Model.motion
  split
  · rename_i h; exact h.1
  exact w.orig

theorem retain_still (o : Cluster K) : Retains (Motion.stay o) := by
  obtain ⟨p,x,y,z,h⟩ := (directions o.v o.general).exists
  exact ⟨p,x,y,z,h,h⟩

def together {p : Odd q → K} (w : ∀ i : Odd q, Model (q i.val) (p i)) : Path q :=
  assemble q (fun i => conicPath q i (w i))

theorem retain_all {p : Odd q → K} (w : ∀ i : Odd q, Model (q i.val) (p i)) (t : K) :
    (∀ j, Retains (together q w t j)) ∧
    (∀ j, (q j).v.core.even = true → together q w t j = Motion.stay (q j)) := by
  constructor
  · intro j
    unfold together assemble
    split
    · rename_i h
      let i : Odd q := ⟨j,h⟩
      have e : conicPath q i (w i) t i.val = (w i).motion t := by simp [conicPath]
      exact (congrArg Retains e).mpr (model_retains _ _)
    exact retain_still _
  intro j h
  simp [together,assemble,h]

theorem marked_polar (i : Odd q) (w : Model (q i.val) s) :
    ∃ (v : Fin (capacity q i) → K → Codomain C q F)
      (f : Fin (capacity q i) → K → Dual K (Domain C q F)),
    Polar.Witness (fun t => contribution C q F (conicPath q i w t) i) (fun j => capacity q i - j.val) v f ∧
    (∀ j, ∃ u : Kˣ, f j 0 = u • jet (inputCoeff C q F i) s (j.castLE (cap_in q i))) ∧
    (∀ j, ∃ u : Kˣ, v j 0 = u • jet (outputCoeff C q F i) s (j.castLE (cap_out q i))) := by
  obtain ⟨v,hv,b,e⟩ := w.expansion (F i.val) i.property.2
  refine ⟨fun j t => embed C q F i (v j t),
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

end
end EPI.Quartet.Cluster
