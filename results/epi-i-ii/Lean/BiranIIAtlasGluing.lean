import BiranIIAtlas
import BiranIIDefectEuler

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

abbrev singleAtlas (r : ℕ) := atlasSections B v (fun _ : Unit => r) (fun _ => p)

theorem atlas_gluing {a c : A} (e : etaleCoordinates K a c)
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
  obtain ⟨l,_,_⟩ := chart_of_etale e
  let ev := fun z : A →ₐ[K] K => z
  let T := toFrame l ev sep
  have ht : ∀ z : A →ₐ[K] K, cotangentIdentity T z :=
    fun z => cotangent_euler _ _ (local_span l ev sep z)
  let P := fun (j : ℕ) (U : Submodule K L) => exactSpace K U (eulerIndex A (sideSections B K v) b - j)
  have E := fun j : ℕ => congrArg (P (tri j)) (atlas_agrees B v h T ht (fun _ : Unit => j) (fun _ => p))
  obtain ⟨d,hd,hh⟩ := conditional_gluing ev (sideSections B K v) p n e sep b hc q hi hb
    ((E k).mp ho) (fun h' => (E (k+1)).mp (ho' h'))
  refine ⟨d,hd,fun x hx => ⟨(hh x hx).1,?_⟩⟩
  exact (congrArg (P (jetLength n)) (atlas_agrees B v h T ht n x)).mpr (hh x hx).2

end
end BiranII
