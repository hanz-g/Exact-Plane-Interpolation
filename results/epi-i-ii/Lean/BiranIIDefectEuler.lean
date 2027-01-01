import BiranIIBubbleCokernel

/-! χ is taken as h⁰ minus an arbitrary nonnegative defect b. In
    the intended application b=h¹ and h²=0. This statement requires
    neither a separate finite-dimensionality nor any positivity input. -/
namespace BiranII
open Module LinearMap
noncomputable section
universe v
variable {K A : Type v} {L U ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Field L] [Algebra K L] [Algebra A L] [IsFractionRing A L] [IsScalarTower K A L]
    [Fintype ι] [Nonempty ι] (ev : U → A →ₐ[K] K) (D : Submodule K L)
    (u : U) (n : ι → ℕ) {k : ℕ}

def eulerIndex (A : Type v) [CommRing A] [Algebra K A] [Algebra A L]
    [IsScalarTower K A L] (D : Submodule K L) (b : ℕ) : ℤ :=
  (finrank K (oldSpace (A := A) D) : ℤ) - b

abbrev oneCentre (j : ℕ) := upstairs ev D (fun _ : Unit => j) (fun _ => u)

theorem conditional_gluing {a c : A} (e : etaleCoordinates K a c)
    (h : ∀ d, (∀ z, ev z d = 0) → d = 0)
    (b : ℕ) (hc : critical (jetLength n) k)
    (q : ι → K × K) (hi : planeDim n q k = 0)
    (hb : Subsingleton (bubbleCokernel n q k))
    (ho : exactSpace K (oneCentre ev D u k) (eulerIndex A D b - tri k))
    (ho' : tri k < jetLength n →
      exactSpace K (oneCentre ev D u (k+1)) (eulerIndex A D b - tri (k+1))) :
    principalOn (chartEval ev) (fun x : ι → U => Function.Injective x ∧
      exactSpace K (upstairs ev D n x) (eulerIndex A D b - jetLength n)) := by
  obtain ⟨l,_,_⟩ := chart_of_etale e
  let T := toFrame l ev h
  have ht : ∀ z, cotangentSpan T (ev z) := local_span l ev h
  let hf := recover_finite ev T ht D (fun _ : Unit => k) (fun _ => u) ho.1
  have hχ : eulerIndex A D b ≤ (finrank K (oldSpace (A := A) D) : ℤ) := by
    unfold eulerIndex
    omega
  obtain ⟨P,hP,hf'⟩ := etale_gluing ev D u n e h hχ hc q hi
    ((bubble_coker_iff n q k hc).mp hb) ho.2 (fun j => (ho' j).2)
  exact ⟨P,hP,fun x hx => ⟨(hf' x hx).1,retain_finite ev T ht D n x hf,(hf' x hx).2⟩⟩

end
end BiranII
