import BiranIIMinor
import BiranIISeam

/-! The shared nonzero parameter for any finite list of binary pairs. -/
namespace BiranII
open Module Polynomial Filter
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

theorem transverse_sum (U V : Submodule K (Fin n → K)) :
    transverse U V ↔ min n (finrank K U + finrank K V) ≤
      finrank K (U ⊔ V : Submodule K (Fin n → K)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V
  have h0 := binary_dimension (U ⊔ V)
  have hn : finrank K (Fin n → K) = n := by simp
  unfold transverse
  omega

theorem transverse_map (U V : Submodule K (Fin n → K))
    (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    transverse (U.map g.toLinearMap) (V.map g.toLinearMap) ↔ transverse U V := by
  unfold transverse
  rw [← Submodule.map_inf _ g.injective,LinearEquiv.finrank_map_eq,
    LinearEquiv.finrank_map_eq,LinearEquiv.finrank_map_eq]

theorem opposite_frames (U V : Submodule K (Fin n → K)) (hU : ordinaryZero U)
    (hV : ordinaryZero V) :
    ∀ᶠ t : K in cofinite, ∀ ht : t ≠ 0,
      transverse (U.map (dilate n t ht).toLinearMap)
        (V.map ((dilate n t ht).trans (flipLine K n)).toLinearMap) := by
  let m := min n (finrank K U + finrank K V)
  have hm : m ≤ n := min_le_left _ _
  let e := edgeRows (finrank K U) hm
  have selected (i : Fin m) : ∃ p : Fin n → K[X],
      (∀ j, (p j).eval 0 = if j = e i then 1 else 0) ∧
      ∀ t, ∀ ht : t ≠ 0, evaluatedColumn p t ∈
        (U.map (dilate n t ht).toLinearMap ⊔
         V.map ((dilate n t ht).trans (flipLine K n)).toLinearMap :
          Submodule K (Fin n → K)) := by
    rcases edge_cover hm (min_le_right n (finrank K U + finrank K V)) i with h|h
    · obtain ⟨p,hp,hv⟩ := low_column U hU (e i) h
      exact ⟨p,hp,fun t ht => Submodule.mem_sup_left (hv t ht)⟩
    · obtain ⟨p,hp,hv⟩ := high_column V hV (e i) h
      exact ⟨p,hp,fun t ht => Submodule.mem_sup_right (hv t ht)⟩
  choose P hp hv using selected
  have eq (i j) : (P j (e i)).eval 0 = if i = j then 1 else 0 := by
    have he : Function.Injective e := edge_injective _ _
    simp only [hp, he.eq_iff]
  refine (eventually_minor P e eq).mono ?_
  intro t h ht
  rw [transverse_sum, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
  exact frame_rank _ h (fun i => hv i t ht)

def binaryMotion (n : ℕ) (a b t : K) (ht : t ≠ 0) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  (((shift b n).trans (dilate n t ht)).trans (flipLine K n)).trans
    ((shift a n).trans (dilate n t ht)).symm

theorem mapped_twice {L : Type*} [AddCommGroup L] [Module K L]
    (U : Submodule K L) (g h : L ≃ₗ[K] L) :
    U.map (g.trans h).toLinearMap = (U.map g.toLinearMap).map h.toLinearMap :=
  Submodule.map_comp g.toLinearMap h.toLinearMap U

theorem relative_motion (U V : Submodule K (Fin n → K)) {a b : K}
    (ha : ordinaryZero (U.map (shift a n).toLinearMap))
    (hb : ordinaryZero (V.map (shift b n).toLinearMap)) :
    ∀ᶠ t : K in cofinite, ∀ ht : t ≠ 0,
      transverse U (V.map (binaryMotion n a b t ht).toLinearMap) := by
  refine (opposite_frames _ _ ha hb).mono ?_
  intro t h ht
  rw [← transverse_map _ _ ((shift a n).trans (dilate n t ht))]
  have e := h ht
  let L := (shift a n).trans (dilate n t ht)
  let R := ((shift b n).trans (dilate n t ht)).trans (flipLine K n)
  have eq : (V.map (binaryMotion n a b t ht).toLinearMap).map L.toLinearMap =
      V.map R.toLinearMap := by
    rw [← mapped_twice]
    have hm : (binaryMotion n a b t ht).trans L = R :=
      LinearEquiv.ext fun x => L.apply_symm_apply (R x)
    rw [hm]
  rw [eq]
  unfold R
  rw [mapped_twice,mapped_twice,mapped_twice]
  rw [mapped_twice] at e
  exact e

theorem simultaneous_motion [CharZero K] {ι : Type*} [Finite ι] {d : ι → ℕ}
    (U V : ∀ i, Submodule K (Fin (d i) → K)) :
    ∀ᶠ a : K in cofinite, ∀ᶠ b : K in cofinite, ∀ᶠ t : K in cofinite,
      ∀ ht : t ≠ 0, ∀ i, transverse (U i) ((V i).map (binaryMotion (d i) a b t ht).toLinearMap) := by
  have au : ∀ᶠ a : K in cofinite, ∀ i, ordinaryZero ((U i).map (shift a (d i)).toLinearMap) :=
    eventually_all.mpr fun i => ordinary_shifts (U i)
  have bv : ∀ᶠ b : K in cofinite, ∀ i, ordinaryZero ((V i).map (shift b (d i)).toLinearMap) :=
    eventually_all.mpr fun i => ordinary_shifts (V i)
  refine au.mono fun a ha => bv.mono fun b hb => ?_
  have both : ∀ᶠ t : K in cofinite, ∀ i, ∀ ht : t ≠ 0,
      transverse (U i) ((V i).map (binaryMotion (d i) a b t ht).toLinearMap) :=
    eventually_all.mpr fun i => relative_motion (U i) (V i) (ha i) (hb i)
  exact both.mono fun _ h ht i => h i ht

end
end BiranII
