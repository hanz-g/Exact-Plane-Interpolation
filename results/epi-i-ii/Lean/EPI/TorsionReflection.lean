import EPI.TorsionAugment

/-! Reflection of coefficient relations in quotient rings. Additional columns need only the finite support of the actual multiplier appearing in a generic relation. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Matrix
variable {ι : Type} [Fintype ι] {x : ι → R K} {y : ι → R L}

theorem quotient_coordinates (t : Coeff p f g) (q : f ≠ 0)
    (l : ∀ i, Coeff p (x i) (y i)) (h : LinearIndependent K (fun i => res f (x i)))
    (b : Coeff p r s) (c : ι → L) (e : ∑ i, c i • res g (y i) = res g s) :
    ∃ k : ι → K, ∑ i, k i • res f (x i) = res f r ∧ ∀ i, Related p (k i) (c i) := by
  have j : g ∣ s - ∑ i, c i • y i := by
    rw [← res_zero,map_sub,map_sum]
    simp only [map_smul,e,sub_self]
  obtain ⟨Q,z⟩ := j
  let u : ι ⊕ Q.support → L := Sum.elim c (fun i => Q.coeff i.val)
  have w : ∑ i, u i • augment y g Q.support i = s := by
    rw [augmented_sum]
    simp only [u,Sum.elim_inl,Sum.elim_inr,expand_self]
    rw [← z,add_sub_cancel]
  obtain ⟨k,v,a⟩ := polynomial_coordinates (augment_related t l Q.support)
    (augment_independent q h Q.support) b u w
  exact ⟨fun i => k (Sum.inl i),(augmented_restriction x f Q.support k).symm.trans
    (congrArg (res f) v),fun i => a (Sum.inl i)⟩

theorem quotient_reflection (t : Coeff p f g) (q : f ≠ 0)
    (U : Submodule K (Coord f)) (Y : Submodule L (Coord g)) :
    (quotientLink p f g).toLink.Reflects U Y := by
  intro I _ x y _ _ a h v w _ _ b c e
  choose X Z l j k using a
  obtain ⟨r,s,d,rfl,rfl⟩ := b
  have u : x = fun i => res f (X i) := (funext j).symm
  have r' : y = fun i => res g (Z i) := (funext k).symm
  rw [u] at h ⊢
  rw [r'] at e
  exact quotient_coordinates t q l h d c e

end
end EPI.Incidence.Coble.Torsion
