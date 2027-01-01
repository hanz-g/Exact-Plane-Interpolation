import BiranIIFatPoints
import BiranIIChartGluing
import BiranIICotangent

/-! Finite gluing for powers of actual maximal ideals. No generic
    orientation, arc family, rank-openness or choice of tangent trace
    is required as an input. -/
namespace BiranII
open Module
noncomputable section
variable {K A V U ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Fintype ι] [FiniteDimensional K V]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A)
  (u : U) (n : ι → ℕ) {k : ℕ} {χ : ℤ}

theorem ideal_gluing (T : Frame K A)
    (h : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z))
    (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (jetLength n) k)
    (q : ι → K × K) (hi : planeDim n q k = 0) (hb : planeExact n q (k+1))
    (ho : (finrank K (fatAt ev C u k) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < jetLength n →
      (finrank K (fatAt ev C u (k+1)) : ℤ) = max (χ - tri (k+1)) 0) :
    principalOn (chartEval ev) (fun x : ι → U => Function.Injective x ∧
      (finrank K (fatAtMany ev C n x) : ℤ) = max (χ - jetLength n) 0) := by
  have hE := fun z => cotangent_euler T _ (ht z)
  have hi' : planeExact n q k := hi.trans (Nat.sub_eq_zero_of_le hc.1).symm
  have e := chart_adjacent T ev C u n h hχ hc (generic_of_one n q k hi') (generic_of_one n q _ hb)
  have left (j : ℕ) := congrArg (fun S : Submodule K V => finrank K S)
    (flag_is_fat ev C T u (hE u) j)
  have right (x : ι → U) := congrArg (fun S : Submodule K V => finrank K S)
    (chart_ker_is_fat ev C T hE n x)
  obtain ⟨P,hP,hx⟩ := e ((congrArg Int.ofNat (left k)).trans ho)
    (fun hg => (congrArg Int.ofNat (left (k+1))).trans (ho' hg))
  exact ⟨P,hP,fun x hx' => ⟨(hx x hx').1,
    (congrArg Int.ofNat (right x).symm).trans (hx x hx').2⟩⟩

end
end BiranII
