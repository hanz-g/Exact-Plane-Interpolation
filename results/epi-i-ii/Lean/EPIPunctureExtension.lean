import EPIAffinePuncturedSection

/-! Uniqueness on all smaller opens, including over a nonreduced base. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {U V W : X.Opens}

theorem regular_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] {r : R} (h : IsLeftRegular r) :
    IsLeftRegular (algebraMap R S r) := by
  suffices p : ∀ z, algebraMap R S r * z = 0 → z = 0 by
    intro a b e
    apply sub_eq_zero.mp
    exact p _ (by rw [mul_sub,sub_eq_zero]; exact e)
  intro z e
  obtain ⟨⟨a,b⟩,k⟩ := IsLocalization.surj M z
  have eq : algebraMap R S (r*a) = algebraMap R S 0 := by
    rw [map_mul,← k,← mul_assoc,e,zero_mul,map_zero]
  obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists M S).mp eq
  have cz : (c : R)*a = c*0 := h (by dsimp only; rw [mul_left_comm,hc,mul_zero,mul_zero])
  apply (IsLocalization.map_units S b).mul_left_inj.mp
  rw [zero_mul,k,← map_zero (algebraMap R S)]
  exact (IsLocalization.eq_iff_exists M S).mpr ⟨c,cz⟩

variable {x y : Γ(X,U)}

theorem dense (hU : IsAffineOpen U) (hx : IsLeftRegular x) (i : V ≤ U)
    {s t : Γ(X,V)} (e : restr (show V ⊓ X.basicOpen x ≤ V from inf_le_left) s =
      restr inf_le_left t) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext X.IsSheaf
  intro p hp
  obtain ⟨a,d,m⟩ := hU.exists_basicOpen_le (⟨p,hp⟩ : V) (i hp)
  refine ⟨X.basicOpen a,d,m,?_⟩
  let z := restr (X.basicOpen_le a) x
  have hz : IsLeftRegular z := by
    let _ := hU.isLocalization_basicOpen a
    exact regular_map (Submonoid.powers a) hx
  have j : X.basicOpen z ≤ V ⊓ X.basicOpen x := by
    rw [show X.basicOpen z = X.basicOpen a ⊓ X.basicOpen x from X.basicOpen_res x _]
    exact inf_le_inf d le_rfl
  let _ := (hU.basicOpen a).isLocalization_basicOpen z
  change restr d s = restr d t
  apply inject hz Γ(X,X.basicOpen z)
  change restr (X.basicOpen_le z) (restr d s) = restr (X.basicOpen_le z) (restr d t)
  have w := congrArg (restr j) e
  rw [chain,chain] at w ⊢
  exact w

theorem extend (hU : IsAffineOpen U) (hx : IsLeftRegular x)
    (hy : IsLeftRegular y) (h : Saturated x y)
    (i : X.basicOpen x ≤ V) (j : X.basicOpen y ≤ V) (k : V ≤ U) (s : Γ(X,V)) :
    ∃! r : Γ(X,U), restr k r = s := by
  obtain ⟨r,⟨a,b⟩,uniq⟩ := pair hU hx hy h i j s
  refine ⟨r,dense hU hx k ?_,?_⟩
  · have t := congrArg (restr (show V ⊓ X.basicOpen x ≤ X.basicOpen x from inf_le_right)) a
    rw [chain,chain] at t
    rw [chain]
    exact t
  · intro z hz
    apply uniq
    rw [← hz,chain,chain]
    exact ⟨rfl,rfl⟩

end
end EPI.Incidence.Coble.Hartogs
