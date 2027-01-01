import EPI.GraphExpansion
import EPI.PairPolynomial

/-! The polynomial unknowns Uⱼ of (13.2), with their bounds, the degree
restriction after reconstruction, and the comparison of all coefficients
0 through L in (13.3), give exactly the full rectangle kernel. -/
namespace EPI.Roster.Rect
open EPI.Sextic.Sample Polynomial Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q U L W : ℕ} {A B D : Contact → K}

def Solves (A B D : Contact → K) (H U L W : ℕ) (w : Pieces K Q) : Prop :=
  PieceBounds H W w ∧ (∀ j, ((assemble A U w).coeff j).natDegree ≤ H) ∧
    Matched A B D (read H Q (assemble A U w)) L

def solutions (A B D : Contact → K) (H Q U L : ℕ) : Submodule K (Pieces K Q) :=
  ((ker (full A B D H Q U L).mulVecLin).map (encodeLinear K H Q)).comap
    (assembleLinear A Q U)

theorem mem_solutions (w : Pieces K Q) :
    w ∈ solutions A B D H Q U L ↔
      ∃ v : Col H Q → K, full A B D H Q U L *ᵥ v = 0 ∧ assemble A U w = encode v := by
  simp only [solutions,Submodule.mem_comap,Submodule.mem_map,mem_ker,mulVecLin_apply]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem solves_iff (sep : Function.Injective (fun e => -A e))
    (p : H+2*Q ≤ 20*U+6*W) (w : Pieces K Q) :
    Solves A B D H U L W w ↔ w ∈ solutions A B D H Q U L := by
  rw [mem_solutions]
  constructor
  · rintro ⟨_,hd,hj⟩
    have hb : Bidegree H Q (assemble A U w) := ⟨assemble_degree A U w,hd⟩
    refine ⟨read H Q (assemble A U w),?_,(encode_read hb).symm⟩
    apply (full_iff sep _).mpr
    exact ⟨(weighted_assemble A U _).mpr ⟨w,(encode_read hb).symm⟩,hj⟩
  rintro ⟨v,hv,he⟩
  refine ⟨piece_bounds v w he p,?_,?_⟩
  · rw [he]
    exact (encode_bounded v).2
  · rw [he,read_encode]
    exact ((full_iff sep _).mp hv).2

theorem solution_image (sep : Function.Injective (fun e => -A e)) :
    (solutions A B D H Q U L).map (assembleLinear A Q U) =
    (ker (full A B D H Q U L).mulVecLin).map (encodeLinear K H Q) := by
  apply Submodule.map_comap_eq_of_le
  intro f hf
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hf
  rw [mem_ker,mulVecLin_apply] at hv
  obtain ⟨w,hw⟩ := (weighted_assemble A U v).mp ((full_iff sep v).mp hv).1
  exact ⟨w,hw⟩

def solutionEquiv (sep : Function.Injective (fun e => -A e)) :
    solutions A B D H Q U L ≃ₗ[K] ker (full A B D H Q U L).mulVecLin :=
  (Submodule.equivMapOfInjective (assembleLinear A Q U) (assemble_injective A U Q) _).trans
    ((LinearEquiv.ofEq _ _ (solution_image sep)).trans
      (Submodule.equivMapOfInjective (encodeLinear K H Q) encode_injective _).symm)

theorem solutionEquiv_eq (sep : Function.Injective (fun e => -A e))
    (w : solutions A B D H Q U L) :
    encode (solutionEquiv sep w).val = assemble A U w.val := by
  let f := Submodule.equivMapOfInjective (encodeLinear K H Q) encode_injective
    (ker (full A B D H Q U L).mulVecLin)
  let g := Submodule.equivMapOfInjective (assembleLinear A Q U) (assemble_injective A U Q)
    (solutions A B D H Q U L)
  let eq := LinearEquiv.ofEq _ _ (solution_image (B := B) (D := D) (H := H)
    (Q := Q) (U := U) (L := L) sep)
  exact congrArg Subtype.val (f.apply_symm_apply (eq (g w)))

theorem solutionEquiv_read (sep : Function.Injective (fun e => -A e))
    (w : solutions A B D H Q U L) :
    (solutionEquiv sep w).val = read H Q (assemble A U w.val) := by
  rw [← solutionEquiv_eq sep w,read_encode]

theorem solution_dimension (sep : Function.Injective (fun e => -A e)) :
    finrank K (solutions A B D H Q U L) =
      finrank K (ker (full A B D H Q U L).mulVecLin) :=
  (solutionEquiv sep).finrank_eq

theorem solution_finite (sep : Function.Injective (fun e => -A e)) :
    FiniteDimensional K (solutions A B D H Q U L) :=
  (solutionEquiv sep).symm.finiteDimensional

end
end EPI.Roster.Rect
