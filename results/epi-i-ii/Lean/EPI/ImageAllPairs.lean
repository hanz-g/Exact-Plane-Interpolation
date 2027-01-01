import EPI.ImageContact

/-! Every indicated pair is an entire fiber of the map of degree two, and the differential is nonzero at each of the twenty-four points. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] [CharZero K] {x : Point K}

theorem mate (o : Marked.Open x) (s : value Marked.system x = 0)
    (n : Option (Fin 11)) (b : Bool) :
    ∃ k : K, k ≠ 0 ∧ involution (spot x (n,b)) = k • spot x (n,!b) := by
  cases n with
  | none =>
    cases b
    · exact ⟨2,by norm_num,by funext i;fin_cases i <;>
        simp [involution,spot,parameter,slot,branch]⟩
    exact ⟨1,one_ne_zero,by funext i;fin_cases i <;>
      simp [involution,spot,parameter,slot,branch]⟩
  | some j =>
    have t := Marked.orbit_eq s j
    cases b
    · exact ⟨_,o.nonzero (j.castAdd 11),by funext i;fin_cases i <;>
        simp [involution,spot,parameter,slot];simpa using t.symm⟩
    exact ⟨_,o.nonzero (j.natAdd 11),by funext i;fin_cases i <;>
      simp [involution,spot,parameter,slot,← t,mul_comm]⟩

theorem spot_unramified (o : Marked.Open x) (s : value Marked.system x = 0)
    (j : Spot) : Unramified (spot x j) := by
  rcases j with ⟨n,b⟩
  obtain ⟨k,l,e⟩ := mate o s n b
  apply unramified
  rw [e,parallel_pair,show ∀ u v : Fin 2 → K, wedge u (k • v) = k * wedge u v by
    intros; simp [wedge];ring]
  exact mul_ne_zero l ((spot_sep o).distinct _ _ (by cases b <;> simp))

theorem spot_fiber (o : Marked.Open x) (s : value Marked.system x = 0)
    (n : Option (Fin 11)) (u : Fin 2 → K) :
    Parallel (pencil u) (pencil (spot x (n,false))) ↔
      ∃ b, Parallel u (spot x (n,b)) := by
  obtain ⟨k,l,e⟩ := mate o s n false
  rw [pencil_fiber,e,Bool.exists_bool]
  have t (v : Fin 2 → K) : Parallel u (k • v) ↔ Parallel u v := by
    rw [parallel_pair,parallel_pair,show wedge u (k • v) = k*wedge u v by
      simp [wedge];ring,mul_eq_zero,or_iff_right l]
  rw [t]
  rfl

theorem distinct_fibers (o : Marked.Open x) (s : value Marked.system x = 0)
    {m n : Option (Fin 11)}
    (e : Parallel (pencil (spot x (m,false))) (pencil (spot x (n,false)))) : m = n := by
  obtain ⟨b,t⟩ := (spot_fiber o s n _).mp e
  by_contra h
  exact (spot_sep o).distinct (m,false) (n,b) (fun v => h (congrArg Prod.fst v))
    (parallel_pair.mp t)

end
end EPI.Incidence.Image
