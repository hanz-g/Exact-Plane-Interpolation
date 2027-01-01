import BiranIISmoothAtlas
import BiranIIAtlasGluing

/-! Finite gluing for a line bundle written on a rational atlas.
    Every secondary chart is modified precisely at its own marked
    points. No witness of finite-dimensionality outside the two
    exact outer tests has to be supplied. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} {L ι ρ : Type*} [Field K] [CharZero K]
  [CommRing A] [Algebra K A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
  (B : ρ → Type*) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] [∀ j, IsDomain (B j)] [∀ j, IsNoetherianRing (B j)]
  [∀ j, IsIntegrallyClosed (B j)] [∀ j, IsFractionRing (B j) L] (v : ρ → L)
  [Fintype ι] [Nonempty ι] (p : A →ₐ[K] K) (n : ι → ℕ) {k : ℕ}

theorem smooth_atlas_gluing (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)
    (sep : ∀ d, (∀ z : A →ₐ[K] K, z d = 0) → d = 0)
    (h : ∀ j, regularTransition (K := K) A (B j) (v j))
    (b : ℕ) (hc : critical (jetLength n) k)
    (q : ι → K × K) (hi : planeDim n q k = 0)
    (hb : Subsingleton (bubbleCokernel n q k))
    (ho : exactSpace K (singleAtlas B v p k) (eulerIndex A (sideSections B K v) b - tri k))
    (ho' : tri k < jetLength n → exactSpace K (singleAtlas B v p (k+1))
      (eulerIndex A (sideSections B K v) b - tri (k+1))) :
    principalOn (chartEval (fun z : A →ₐ[K] K => z)) (fun x : ι → A →ₐ[K] K =>
      Function.Injective x ∧ exactSpace K (atlasSections B v n x)
        (eulerIndex A (sideSections B K v) b - jetLength n)) := by
  let P := fun (j : ℕ) (U : Submodule K L) => exactSpace K U (eulerIndex A (sideSections B K v) b - j)
  have E := fun j : ℕ => congrArg (P (tri j)) (smooth_atlas B v h sep sm dim (fun _ : Unit => j) (fun _ => p))
  obtain ⟨d,hd,hh⟩ := smooth_gluing (sideSections B K v) sep sm dim p n b hc q hi hb
    ((E k).mp ho) (fun h' => (E (k+1)).mp (ho' h'))
  refine ⟨d,hd,fun x hx => ⟨(hh x hx).1,?_⟩⟩
  exact (congrArg (P (jetLength n)) (smooth_atlas B v h sep sm dim n x)).mpr (hh x hx).2

end
end BiranII
