import EPINativeHopfRankOneCone
import TauCeti.RingTheory.FiniteType.PointSeparation
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Hopf's dimension inequality over any algebraically closed field.
This uses the actual affine rank-one cone and the ordinary Krull height
theorem, not an assumed dimension theorem about its projectivization. -/
namespace EPI.NativeHopf
open Finset MvPolynomial
open Module LinearMap
set_option autoImplicit false
noncomputable section
universe u v w x

variable (k : Type u) [Field k] [IsAlgClosed k]

def outputForm (a b c : ℕ)
    (t : Fin c → Fin (a+1) → Fin (b+1) → k) (l : Fin c) : cone k a b :=
  ∑ i, ∑ j, algebraMap k (cone k a b) (t l i j) * z k a b i j

/-- No zero divisors for an actual bilinear coordinate map imply the
Hopf dimension inequality, including zero-dimensional output. -/
theorem coordinate_hopf (a b c : ℕ)
    (t : Fin c → Fin (a+1) → Fin (b+1) → k)
    (hn : ∀ (x : Fin (a+1) → k) (y : Fin (b+1) → k),
      (∀ l : Fin c, ∑ i, ∑ j, t l i j * x i * y j = 0) →
      x = 0 ∨ y = 0) :
    a+b+1 ≤ c := by
  classical
  let R := cone k a b
  let T : Finset R := univ.image (outputForm k a b c t)
  let G : Ideal R := Ideal.span (T : Set R)
  have hForm (l : Fin c) : outputForm k a b c t l ∈ G :=
    Ideal.subset_span (mem_image_of_mem _ (mem_univ l))
  have hGO : G ≤ origin k a b := by
    apply Ideal.span_le.mpr
    intro s hs
    obtain ⟨l,_,rfl⟩ := mem_image.mp hs
    rw [origin_eq_ker]
    apply RingHom.mem_ker.mpr
    change originEval k a b (outputForm k a b c t l) = 0
    simp only [outputForm,map_sum,map_mul]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [originEval_z,mul_zero]
  have hz (i : Fin (a+1)) (j : Fin (b+1)) : z k a b i j ∈ G.radical := by
    apply (TauCeti.mem_radical_iff_forall_algHom_apply_eq_zero
      (k := k) (K := k) G (z k a b i j)).mpr
    intro f hf
    by_contra hNZ
    let d := f (z k a b i j)
    let x : Fin (a+1) → k := fun u => f (z k a b u j)
    let y : Fin (b+1) → k := fun v => f (z k a b i v) / d
    have hx : x ≠ 0 := fun h => hNZ (congrFun h i)
    have hy : y ≠ 0 := by
      intro h
      have he : y j = 1 := div_self hNZ
      have hz0 : y j = 0 := congrFun h j
      exact one_ne_zero (he.symm.trans hz0)
    have hFact (u : Fin (a+1)) (v : Fin (b+1)) :
        f (z k a b u v) = x u * y v := by
      have hR := congrArg f (rank_one_relation k a b u i v j)
      simp only [map_mul] at hR
      change f (z k a b u v) * d = f (z k a b u j) * f (z k a b i v) at hR
      calc
        f (z k a b u v) = f (z k a b u v) * d / d :=
          (mul_div_cancel_right₀ _ hNZ).symm
        _ = f (z k a b u j) * f (z k a b i v) / d := congrArg (fun s : k => s / d) hR
        _ = x u * y v := mul_div_assoc _ _ _
    have hZero (l : Fin c) : ∑ u, ∑ v, t l u v * x u * y v = 0 := by
      have h0 : f (outputForm k a b c t l) = 0 := RingHom.mem_ker.mp (hf (hForm l))
      have hScalar (r : k) : f (algebraMap k (cone k a b) r) = r :=
        (f.commutes r).trans (Algebra.algebraMap_self_apply r)
      simp only [outputForm, map_sum, map_mul, hScalar, hFact] at h0
      simpa only [mul_assoc] using h0
    exact (hn x y hZero).elim hx hy
  let : (origin k a b).IsPrime := (origin_isMaximal k a b).isPrime
  have hRad : G.radical = origin k a b :=
    le_antisymm ((origin_isMaximal k a b).isPrime.radical_le_iff.mpr hGO)
      (Ideal.span_le.mpr (by rintro _ ⟨⟨i,j⟩,rfl⟩; exact hz i j))
  have hMin : origin k a b ∈ G.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes,hRad,Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hHeight : (origin k a b).height ≤ T.card :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset hMin
  have hCard : T.card ≤ c := by
    calc
      T.card ≤ (univ : Finset (Fin c)).card := card_image_le
      _ = c := by simp
  have hAll : ((a+b+1 : ℕ) : ℕ∞) ≤ (c : ℕ∞) :=
    (origin_height_lower k a b).trans (hHeight.trans (by exact_mod_cast hCard))
  exact_mod_cast hAll

/-- Hopf's inequality for the actual bilinear map on any finite-dimensional
nonzero pair of source spaces. This is the form used by the dual of
H¹ multiplication by a nonzero section on an integral Cartier curve. -/
theorem bilinear_hopf
    {V : Type v} {W : Type w} {Z : Type x}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
    (B : V →ₗ[k] W →ₗ[k] Z)
    (hV : 0 < finrank k V) (hW : 0 < finrank k W)
    (hn : ∀ v w, B v w = 0 → v = 0 ∨ w = 0) :
    finrank k V + finrank k W - 1 ≤ finrank k Z := by
  classical
  let a := finrank k V - 1
  let b := finrank k W - 1
  let c := finrank k Z
  have ha : finrank k V = a+1 := by dsimp [a]; omega
  have hb : finrank k W = b+1 := by dsimp [b]; omega
  let eV := Module.finBasisOfFinrankEq k V ha
  let eW := Module.finBasisOfFinrankEq k W hb
  let eZ := Module.finBasis k Z
  let t : Fin c → Fin (a+1) → Fin (b+1) → k :=
    fun l i j => eZ.equivFun (B (eV i) (eW j)) l
  have hCoords (x : Fin (a+1) → k) (y : Fin (b+1) → k)
      (h0 : ∀ l : Fin c, ∑ i, ∑ j, t l i j * x i * y j = 0) :
      x = 0 ∨ y = 0 := by
    let v := eV.equivFun.symm x
    let w := eW.equivFun.symm y
    have hsum : B v w = ∑ i, ∑ j, (x i * y j) • B (eV i) (eW j) := by
      change B (eV.equivFun.symm x) (eW.equivFun.symm y) = _
      rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply]
      simp_rw [map_sum₂,map_sum,map_smul₂,map_smul,smul_smul]
    have hzero : B v w = 0 := by
      apply eZ.equivFun.injective
      rw [map_zero, hsum]
      funext l
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      simpa only [t,mul_assoc,mul_left_comm,mul_comm] using h0 l
    exact (hn v w hzero).imp
      (fun h => eV.equivFun.symm.injective (h.trans (map_zero _).symm))
      (fun h => eW.equivFun.symm.injective (h.trans (map_zero _).symm))
  have hdim := coordinate_hopf k a b c t hCoords
  omega

end
end EPI.NativeHopf
