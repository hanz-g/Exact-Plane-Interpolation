import EPIPaperIIOddFixedEdges

/-! Paper II, Theorem 9.2. Attain the disjoint-pair rank by a common choice of directions and speeds. -/
namespace EPI.Quartet.Cluster
noncomputable section
set_option autoImplicit false
open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter Module BiranII
variable {K V U I : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  [DecidableEq I] [Fintype I] [FiniteDimensional K V] [FiniteDimensional K U]

open EPI.Quartet.Conic
variable [CharZero K]

omit [Fintype I] [FiniteDimensional K V] [FiniteDimensional K U] in
theorem marked_expansions {p : Odd q → K}
    (w : ∀ i : Odd q, Model (q i.val) (p i)) :
    ∃ (v : ∀ i, Fin (capacity q i) → K → Codomain C q F)
      (f : ∀ i, Fin (capacity q i) → K → Dual K (Domain C q F)),
      Polar.Expanded (fun i t => contribution C q F (together q w t) i) v f ∧
      Polar.Leading f (inputCoeff C q F) (cap_in q) p ∧
      Polar.Leading v (outputCoeff C q F) (cap_out q) p := by
  choose v f g a b using fun i => marked_polar C q F i (w i)
  refine ⟨v,f,fun i => ?_,a,b⟩
  have t : (fun z => contribution C q F (together q w z) i) =
      (fun z => contribution C q F (conicPath q i (w i) z) i) :=
    funext (assembled C q F (fun j => conicPath q j (w j)) i)
  exact (congrArg (fun y => Polar.Witness y (fun j => capacity q i - j.val) (v i) (f i)) t).mpr
    (g i)

theorem odd_attainment :
    ∃ (r : ∀ i, Motion (q i)) (s : I → Scale K),
      (∀ j, Retains (r j)) ∧
      (∀ j, (q j).v.core.even = true → r j = Motion.stay (q j)) ∧
      oddMinimum C q F ≤ firstRank (aligned C q F r s) ∧
      ∀ (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L],
        finrank L (ker (genericMap L (raw C q F r s))) + oddMinimum C q F ≤ k C q F := by
  obtain ⟨x,l,hx,g,h⟩ := (allocate_iff C q F).mp le_rfl
  obtain ⟨p,hp,u,w⟩ := realize (inputCoeff C q F) (outputCoeff C q F)
    (l.trans (cap_in q)) (l.trans (cap_out q)) g h
      (fun i => models (q i.val) i.property.1 i.property.2)
  let W := fun i => (hp i).some
  let r := together q W
  obtain ⟨v,f,e,A,B⟩ := marked_expansions C q F W
  have b := Polar.from_jets e A B l u w
  have nz : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  obtain ⟨t,y,t0⟩ := (b.and nz).exists
  let a := fun i => t^(capacity q i-x i)
  have ha : ∀ i, a i ≠ 0 := fun _ => pow_ne_zero _ t0
  have R : oddMinimum C q F ≤ firstRank (aligned C q F (r t) (speeds q a ha)) := by
    rw [first_eq C q F (r t) a ha]
    exact hx.symm.trans_le y
  refine ⟨r t,speeds q a ha,(retain_all q W t).1,(retain_all q W t).2,R,fun L _ _ _ => ?_⟩
  exact (Nat.add_le_add_left R _).trans (aligned_obstruction C q F (r t) (speeds q a ha) L)

end
end EPI.Quartet.Cluster
