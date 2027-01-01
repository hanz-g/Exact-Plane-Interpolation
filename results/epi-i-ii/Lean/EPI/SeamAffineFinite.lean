import EPI.SeamAffineLocus

/-! An irreducible plane curve cannot lie in a finite list. Projection to each axis would force both independent linear equations to share its prime factor. -/
namespace EPI.Incidence.Coble.SeamAffine
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.SeamFlat
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open MvPolynomial Image
variable {z w : Fin 2 → K} {F G P Q D : Bin K} {S T : Expansion K m}
variable {α : Type*} [Fintype α] {u : α → Fin 2 → K}

theorem prime_project [IsAlgClosed K] (h : Prime D)
    (r : ∀ z, eval z D = 0 → ∃ j, z = u j) (i : Fin 2) :
    ∃ y : K, D ∣ X i - C y := by
  let f (j : α) : Bin K := X i - C (u j i)
  have p : D ∣ ∏ j, f j := by
    apply vanishing h
    intro z k
    obtain ⟨j,rfl⟩ := r z k
    rw [map_prod]
    apply Finset.prod_eq_zero (mem_univ j)
    simp [f]
  obtain ⟨j,_,b⟩ := (h.dvd_finsetProd_iff _).mp p
  exact ⟨u j i,b⟩

theorem unit_of_few [IsAlgClosed K] (a : D ≠ 0)
    (r : ∀ z, eval z D = 0 → ∃ j, z = u j) : IsUnit D := by
  by_contra b
  obtain ⟨g,t,l⟩ := WfDvdMonoid.exists_irreducible_factor b a
  have h := t.prime
  have f (z) (k : eval z g = 0) : ∃ j, z = u j := by
    obtain ⟨p,s⟩ := l
    exact r z (by rw [s,map_mul,k,zero_mul])
  obtain ⟨x,d⟩ := prime_project h f 0
  obtain ⟨y,e⟩ := prime_project h f 1
  obtain ⟨w,k⟩ := prime_zero h
  have v := common_tangent k d e 1 0
  simp only [map_sub,pderiv_C,pderiv_X_self,
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),sub_zero,map_one,map_zero,
    one_mul,zero_mul] at v
  exact one_ne_zero v
end
end EPI.Incidence.Coble.SeamAffine
