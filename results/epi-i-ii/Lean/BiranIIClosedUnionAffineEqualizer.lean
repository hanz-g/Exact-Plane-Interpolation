import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Abel

/-! Exact affine overlap equalizer for closed components. No
cohomological or global gluing statement is inferred by this file. -/
namespace BiranII.ClosedUnionAffineEqualizer
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {A : Type u} [CommRing A]
theorem closed_union_quotient_pair
    (I J : Ideal A) :
    let a : A ⧸ (I ⊓ J) →+* A ⧸ I := Ideal.Quotient.factor inf_le_left
    let b : A ⧸ (I ⊓ J) →+* A ⧸ J := Ideal.Quotient.factor inf_le_right
    let c : A ⧸ I →+* A ⧸ (I ⊔ J) := Ideal.Quotient.factor le_sup_left
    let d : A ⧸ J →+* A ⧸ (I ⊔ J) := Ideal.Quotient.factor le_sup_right
    Function.Injective (fun x => (a x,b x)) ∧
    ∀ (x : A ⧸ I) (y : A ⧸ J),
      c x = d y ↔ ∃ z : A ⧸ (I ⊓ J), a z = x ∧ b z = y := by
  intro a b c d
  have hc (x : A) : c (Ideal.Quotient.mk I x) = Ideal.Quotient.mk (I ⊔ J) x :=
    Ideal.Quotient.factor_mk le_sup_left x
  have hd (x : A) : d (Ideal.Quotient.mk J x) = Ideal.Quotient.mk (I ⊔ J) x :=
    Ideal.Quotient.factor_mk le_sup_right x
  have ha (x : A) : a (Ideal.Quotient.mk (I ⊓ J) x) = Ideal.Quotient.mk I x :=
    Ideal.Quotient.factor_mk inf_le_left x
  have hb (x : A) : b (Ideal.Quotient.mk (I ⊓ J) x) = Ideal.Quotient.mk J x :=
    Ideal.Quotient.factor_mk inf_le_right x
  constructor
  · intro x y hxy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hi : Ideal.Quotient.mk I r = Ideal.Quotient.mk I s :=
      (ha r).symm.trans ((congrArg Prod.fst hxy).trans (ha s))
    have hj : Ideal.Quotient.mk J r = Ideal.Quotient.mk J s :=
      (hb r).symm.trans ((congrArg Prod.snd hxy).trans (hb s))
    exact Ideal.Quotient.eq.mpr ⟨Ideal.Quotient.eq.mp hi, Ideal.Quotient.eq.mp hj⟩
  · intro x y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    constructor
    · intro hxy
      have hs : r - s ∈ I ⊔ J :=
        Ideal.Quotient.eq.mp ((hc r).symm.trans (hxy.trans (hd s)))
      obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp hs
      refine ⟨Ideal.Quotient.mk (I ⊓ J) (r - v), ?_, ?_⟩
      · rw [ha]
        apply Ideal.Quotient.eq.mpr
        have h : (r - v) - r = -v := by abel
        rw [h]
        exact I.neg_mem hv
      · rw [hb]
        apply Ideal.Quotient.eq.mpr
        have h : (r - v) - s = w := by
          calc
            (r - v) - s = (r - s) - v := by abel
            _ = w := by rw [← he]; abel
        rw [h]
        exact hw
    · rintro ⟨z,haz,hbz⟩
      obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [ha] at haz
      rw [hb] at hbz
      calc
        c (Ideal.Quotient.mk I r) = c (Ideal.Quotient.mk I w) := congrArg c haz.symm
        _ = Ideal.Quotient.mk (I ⊔ J) w := hc w
        _ = d (Ideal.Quotient.mk J w) := (hd w).symm
        _ = d (Ideal.Quotient.mk J s) := congrArg d hbz

theorem closed_quotient_sup_finite_intersection
    {ι : Type w} [Finite ι] (I : Ideal A) (J : ι → Ideal A)
    (h : Pairwise (fun i j => J i ⊔ J j = ⊤)) :
    I ⊔ (⨅ i, J i) = ⨅ i, I ⊔ J i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let f : A →+* A ⧸ I := Ideal.Quotient.mk I
  have hJ : ∏ i : ι, J i = ⨅ i, J i := by
    have h' : ((↑(Finset.univ : Finset ι)) : Set ι).Pairwise (fun i j => IsCoprime (J i) (J j)) :=
      fun _ _ _ _ hij => Ideal.isCoprime_iff_sup_eq.mpr (h hij)
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) h'
  have hmap : Pairwise (fun i j => (J i).map f ⊔ (J j).map f = ⊤) := by
    intro i j hij
    rw [← Ideal.map_sup, h hij, Ideal.map_top]
  have hK : ∏ i : ι, (J i).map f = ⨅ i, (J i).map f := by
    have h' : ((↑(Finset.univ : Finset ι)) : Set ι).Pairwise (fun i j => IsCoprime ((J i).map f) ((J j).map f)) :=
      fun _ _ _ _ hij => Ideal.isCoprime_iff_sup_eq.mpr (hmap hij)
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) h'
  have hQ (K : Ideal A) : (K.map f).comap f = I ⊔ K := by
    calc
      (K.map f).comap f = K ⊔ RingHom.ker f :=
        Ideal.comap_map_of_surjective' f Ideal.Quotient.mk_surjective K
      _ = I ⊔ K := by
        change K ⊔ RingHom.ker (Ideal.Quotient.mk I) = I ⊔ K
        rw [Ideal.mk_ker, sup_comm]
  have hF : (⨅ i, J i).map f = ⨅ i, (J i).map f := by
    rw [← hJ, ← hK]
    exact map_prod (Ideal.mapHom f) _ _
  calc
    I ⊔ (⨅ i, J i) = ((⨅ i, J i).map f).comap f := (hQ _).symm
    _ = (⨅ i, (J i).map f).comap f :=
      congrArg (fun H : Ideal (A ⧸ I) => H.comap f) hF
    _ = ⨅ i, ((J i).map f).comap f := Ideal.comap_iInf f _
    _ = ⨅ i, I ⊔ J i := iInf_congr (fun i => hQ (J i))

end
end BiranII.ClosedUnionAffineEqualizer
