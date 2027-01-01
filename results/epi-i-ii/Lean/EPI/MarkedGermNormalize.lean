import EPI.MarkedGermTangent

/-! Fixing a nonzero coefficient of a marked equation costs no jet directions. The correction is just a multiple of that equation. -/
namespace EPI.Incidence.Coble.Germ
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {dx : Motion K} {τ : Fin 4 ↪ Ten}
variable {v' : Ten → L × L} {f' p' : R L}
variable {Z V : Variables → K} {H : Chart}

open Deform

variable {g₀ : R K} {i : Column n} {Y : Values K a}


theorem pivot (t : f ≠ 0) (h : f.totalDegree < n) :
    ∃ i : Column n, pack n f i ≠ 0 := by
  by_contra! k
  apply t
  rw [← unpack_pack (n:=n) (P:=f) (Or.inr h),show pack n f = 0 from funext k]
  simp [Seam.unpack]

theorem restore (t : f ∈ sections v a) (h : pack n f i ≠ 0)
    (d : differential v a f dx = (LinearMap.range (Normal.matrix v a).mulVecLin).mkQ Y)
    (w : K) :
    ∃ p : R K, p.totalDegree ≤ a.1.toNat ∧ changeTest v a f p dx = Y ∧ pack n p i = w := by
  obtain ⟨b,rfl⟩ := local_onto v a Y
  obtain ⟨q,bq,k⟩ := differential_iff.mp d
  let c := (w-pack n q i) / pack n f i
  refine ⟨q + c • f,?_,?_,?_⟩
  · rw [smul_eq_C_mul]
    apply (totalDegree_add _ _).trans
    refine max_le bq ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C,zero_add]
    exact (mem_sections.mp t).1
  · rw [changeTest,jet_equiv] at k ⊢
    intro j
    have y := k j
    rw [Normal.derivative] at y ⊢
    rw [add_right_comm,add_sub_right_comm,smul_eq_C_mul]
    exact Ideal.add_mem _ y (Ideal.mul_mem_left _ _ ((mem_sections.mp t).2 j))
  rw [pack,smul_eq_C_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul]
  change pack n q i + c * pack n f i = w
  unfold c
  rw [div_mul_cancel₀ _ h,add_sub_cancel]

theorem choose_motion (t : MarkedResult π (point e) v' f' p') (τ : Fin 4 ↪ Ten)
    (u : Four L) (y : Coker v' fast × Coker v' slow) :
    ∃ dx, jointMap v' f' p' dx = y ∧ readFour L τ dx = u := by
  obtain ⟨z,b⟩ := t.slice τ y
  obtain ⟨w,k,r⟩ := four_motions (projective_frame t.rigid.1.marks)
    t.fast_mem t.slow_actual.mem τ u
  have l : readFour L τ z.val = 0 := z.property
  exact ⟨z.val+w,by rw [map_add,k,add_zero]; exact b,by rw [map_add,l,zero_add,r]⟩

end
end EPI.Incidence.Coble.Germ
