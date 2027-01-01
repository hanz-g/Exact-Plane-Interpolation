import Mathlib.RingTheory.Localization.Ideal

/-! Primality and exact extension-contraction of the same principal ideal
after inverting a disjoint separator. This is independent of Rees types. -/
namespace EPI.CobleRadiusPrime

universe u

theorem span_prime_and_nonmem_away {A : Type u} [CommRing A]
    (r s G : A) (hp : (Ideal.span {r}).IsPrime)
    (hs : s ∉ Ideal.span {r}) (hG : G ∉ Ideal.span {r}) :
    let ρ : A →+* Localization.Away s := algebraMap A (Localization.Away s)
    let P : Ideal (Localization.Away s) := Ideal.span {ρ r}
    P.IsPrime ∧ ρ G ∉ P := by
  let L := Localization.Away s
  let ρ : A →+* L := algebraMap A (Localization.Away s)
  let Q : Ideal A := Ideal.span {r}
  let P : Ideal L := Ideal.span {ρ r}
  have hd : Disjoint (Submonoid.powers s : Set A) (Q : Set A) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨n,rfl⟩ hn
    exact hs (hp.mem_of_pow_mem n hn)
  have hM : Q.map ρ = P := by
    change (Ideal.span {r}).map ρ = Ideal.span {ρ r}
    rw [Ideal.map_span, Set.image_singleton]
  have hP : (Q.map ρ).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) L Q hp hd
  have hCon : (Q.map ρ).comap ρ = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s) L hp hd
  change P.IsPrime ∧ ρ G ∉ P
  refine ⟨(congrArg (fun J : Ideal L => J.IsPrime) hM).mp hP, fun h => ?_⟩
  have hx : G ∈ (Q.map ρ).comap ρ :=
    (congrArg (fun J : Ideal L => ρ G ∈ J) hM).mpr h
  exact hG ((congrArg (fun J : Ideal A => G ∈ J) hCon).mp hx)

end EPI.CobleRadiusPrime
