import BiranIIFiniteSmooth

/-! Exact finite gluing on all affine exceptional charts of a smooth
    surface with no prior trivialization of the tangent bundle. -/
namespace BiranII
open Module
noncomputable section
universe u
variable {K A : Type u} {L ι : Type*} [Field K] [CharZero K] [CommRing A]
  [Algebra K A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Field L] [Algebra K L] [Algebra A L] [IsFractionRing A L] [IsScalarTower K A L]
  (D : Submodule K L)
  (sep : ∀ a, (∀ z : A →ₐ[K] K, z a = 0) → a = 0)
  (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)

include sep sm dim

theorem centre_equiv (u : A →ₐ[K] K) (j : ℕ) :
    Nonempty (fatAt id (oldSpace (A := A) D).subtype u j ≃ₗ[K] oneCentre id D u j) := by
  have e := smooth_section_equiv D sep sm dim (fun _ : Unit => j) (fun _ => u)
  rw [fatAtMany,iInf_const] at e
  exact e

theorem smooth_gluing [Fintype ι] [Nonempty ι] (u : A →ₐ[K] K)
    (n : ι → ℕ) {k : ℕ} (b : ℕ) (hc : critical (jetLength n) k)
    (q : ι → K × K) (hi : planeDim n q k = 0)
    (hb : Subsingleton (bubbleCokernel n q k))
    (ho : exactSpace K (oneCentre id D u k) (eulerIndex A D b - tri k))
    (ho' : tri k < jetLength n →
      exactSpace K (oneCentre id D u (k+1)) (eulerIndex A D b - tri (k+1))) :
    principalOn (chartEval id) (fun x : ι → A →ₐ[K] K => Function.Injective x ∧
      exactSpace K (upstairs id D n x) (eulerIndex A D b - jetLength n)) := by
  let C := (oldSpace (A := A) D).subtype
  obtain ⟨e⟩ := centre_equiv D sep sm dim u k
  obtain ⟨e'⟩ := centre_equiv D sep sm dim u (k+1)
  let _ := ho.1
  let _ := finite_smooth sep sm dim C u k (Module.Finite.equiv e.symm)
  have hχ : eulerIndex A D b ≤ (finrank K (oldSpace (A := A) D) : ℤ) := by
    unfold eulerIndex
    omega
  obtain ⟨P,hP,h⟩ := smooth_ideal_gluing C u n sm dim sep hχ hc q hi
    ((bubble_coker_iff n q k hc).mp hb) ((congrArg Int.ofNat e.finrank_eq).trans ho.2)
    (fun j => (congrArg Int.ofNat e'.finrank_eq).trans (ho' j).2)
  refine ⟨P,hP,fun x hx => ⟨(h x hx).1,?_⟩⟩
  obtain ⟨f⟩ := smooth_section_equiv D sep sm dim n x
  exact ⟨Module.Finite.equiv f,(congrArg Int.ofNat f.finrank_eq).symm.trans (h x hx).2⟩

end
end BiranII
