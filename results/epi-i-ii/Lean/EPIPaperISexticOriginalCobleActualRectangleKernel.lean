import EPIPaperISexticOriginalCobleActualRectangleRoster

/-! The actual and tabulated rows need not be ordered alike. The table
    separates the ten constant rows and may also include rows above the
    z-degree. Those rows are zero. Both systems have literally the same
    kernel on the same rectangle. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPI.ProductTwistCoefficientBox
open EPI.Sextic.Sample EPI.Roster EPI.Roster.Rect Matrix LinearMap Module
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_roster_rectangle_same_kernel (h p t w : ℕ) (u₀ : ℤ) :
    ker (originalCobleRectangleConstraintMatrix K h p t w u₀).mulVecLin =
      ker (Five.table (coords K) h p u₀ (min h (t/2)) w).mulVecLin := by
  let L := min h (t/2)
  let T := originalCobleRectangleConstraintMatrix K h p t w u₀
  let A := coords K
  let B := prefactor A (phi A) u₀ w
  let D := scale A
  let R (g : Fin 5) (q : Test) (a : Grid h p) := row A B D h g a.1.val a.2.val q
  have eOpp (g : Fin 5) (i : Fin 2) (b : Bool)
      (r : Fin (p+1)) (l : Fin (u₀.toNat-2*r.val)) :
      T (Sum.inl ((b,(i,g)),⟨r,l⟩)) = R g (.opposite i b r.val l.val) :=
    funext (original_roster_opposite_entry K h p t w u₀ g i b r l)
  have ePair (g : Fin 5) (i : Fin 2) (k : Fin (L+1)) :
      T (Sum.inr ((i,g),k)) = R g (.matchAt i k.val) :=
    funext (original_roster_match_entry K h p t w u₀ g i k)
  ext v
  rw [mem_ker,mem_ker]
  change T *ᵥ v = 0 ↔ full A B D h p u₀.toNat L *ᵥ v = 0
  constructor
  · intro hv
    have pair (g : Fin 5) (i : Fin 2) (k : ℕ) (hk : k ≤ L) : R g (.matchAt i k) ⬝ᵥ v = 0 := by
      rw [← ePair g i ⟨k,Nat.lt_succ_of_le hk⟩]
      exact congrFun hv _
    funext q
    rcases q with ⟨g,e⟩ | ⟨g,i⟩
    · change R g ((tests u₀.toNat L).get e) ⬝ᵥ v = 0
      have ht := (tests u₀.toNat L).get_mem e
      cases he : (tests u₀.toNat L).get e with
      | opposite i b r l =>
        rw [he] at ht
        have ha := valid_test _ ht
        by_cases hr : r ≤ p
        · rw [← eOpp g i b ⟨r,Nat.lt_succ_of_le hr⟩ ⟨l,ha⟩]
          exact congrFun hv _
        · have hz : R g (.opposite i b r l) = 0 := by
            funext a
            have hn := Nat.choose_eq_zero_of_lt (show a.2.val < r by omega)
            simp only [R,Rect.row,Rect.raw,hn,Nat.cast_zero,zero_mul,Pi.zero_apply]
          rw [hz,zero_dotProduct]
      | matchAt i k =>
        rw [he] at ht
        exact pair g i k (valid_test _ ht)
    · exact pair g i 0 (Nat.zero_le _)
  · intro hv
    have test (g : Fin 5) (q : Test) (hq : q ∈ tests u₀.toNat L) : R g q ⬝ᵥ v = 0 := by
      obtain ⟨e,rfl⟩ := List.mem_iff_get.mp hq
      exact congrFun hv (.inl (g,e))
    funext q
    rcases q with ⟨⟨b,i,g⟩,⟨r,l⟩⟩ | ⟨⟨i,g⟩,⟨k,hk⟩⟩
    · change T _ ⬝ᵥ v = 0
      rw [eOpp]
      exact test g _ (has_opposite l.isLt i b)
    · change T _ ⬝ᵥ v = 0
      rw [ePair]
      cases k with
      | zero => exact congrFun hv (.inr (g,i))
      | succ n => exact test g _ (has_match (show n < L by omega) i)

theorem original_roster_rectangle_nullity (h p t w : ℕ) (u₀ : ℤ) :
    Fintype.card (Grid h p) - (originalCobleRectangleConstraintMatrix K h p t w u₀).rank =
      finrank K (system (coords K) (phi (coords K)) h p u₀ (min h (t/2)) w) := by
  rw [system,solution_dimension (coords_separated K)]
  change _ = finrank K (ker (Five.table (coords K) h p u₀ (min h (t/2)) w).mulVecLin)
  rw [← original_roster_rectangle_same_kernel K h p t w u₀]
  have e := (originalCobleRectangleConstraintMatrix K h p t w u₀).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_pi] at e
  rw [← e, Nat.add_sub_cancel_left]

end EPIPaperISexticProj.E0AlgebraicSpecialization
