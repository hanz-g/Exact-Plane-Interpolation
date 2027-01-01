import EPI.TransverseBoth

/-! Simultaneous splitting of the two connecting maps on velocities.
This calculation is independent of the coordinates on either H¹. -/
namespace EPI.Incidence.Coble.Transverse
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet Module
universe u v w
variable {K : Type u} [Field K] {U : Type v} [AddCommGroup U] [Module K U]
    {V : Type w} [AddCommGroup V] [Module K V]
    {p : Ten → K × K} {f s : R K}

def simultaneous (f s : R K) (x : LocalData K →ₗ[K] U) (y : LocalData K →ₗ[K] V) :
    Motion K →ₗ[K] U × V :=
  (x.comp (velocityData f)).prod (y.comp (velocityData s))

def SplitOnMotion (p : Ten → K × K) (f s : R K)
    (x : LocalData K →ₗ[K] U) (y : LocalData K →ₗ[K] V) : Prop :=
  let J := simultaneous f s x y
  finrank K U = 10 ∧ finrank K V = 1 ∧
  Function.Surjective J ∧ (∃ r : U × V →ₗ[K] Motion K, J.comp r = LinearMap.id) ∧
  finrank K (LinearMap.ker J) = 9 ∧
  ∀ z, z ∈ LinearMap.ker J ↔ Normal.Lift p fast f z ∧ Normal.Lift p slow s z

theorem split_motion (o : Function.Surjective (jointMap p f s))
    (a : finrank K (Coker p fast) = 10) (b : finrank K (Coker p slow) = 1)
    {x : LocalData K →ₗ[K] U} {y : LocalData K →ₗ[K] V}
    (g : U ≃ₗ[K] Coker p fast) (h : V ≃ₗ[K] Coker p slow)
    (gx : ∀ z, g (x z) = obstruction p fast z)
    (hy : ∀ z, h (y z) = obstruction p slow z) : SplitOnMotion p f s x y := by
  let J := simultaneous f s x y
  let e := g.prodCongr h
  have t (z) : e (J z) = jointMap p f s z :=
    Prod.ext (gx (velocityData f z)) (hy (velocityData s z))
  have onto : Function.Surjective J := by
    intro w
    obtain ⟨z,hz⟩ := o (e w)
    exact ⟨z,e.injective ((t z).trans hz)⟩
  have hu := g.finrank_eq.trans a
  have hv := h.finrank_eq.trans b
  have r := LinearMap.range_eq_top.mpr onto
  refine ⟨hu,hv,onto,J.exists_rightInverse_of_surjective r,?_,?_⟩
  · let _ : FiniteDimensional K U := Module.Finite.equiv g.symm
    let _ : FiniteDimensional K V := Module.Finite.equiv h.symm
    have j := J.finrank_range_add_finrank_ker
    have m : finrank K (Motion K) = 20 := by
      simp [Motion,Vec,Ten,finrank_pi_fintype]
    rw [r,finrank_top,finrank_prod,hu,hv,m] at j
    change finrank K (LinearMap.ker J) = 9
    omega
  · intro z
    rw [LinearMap.mem_ker,← map_eq_zero_iff e e.injective,t]
    exact (show jointMap p f s z = 0 ↔
        differential p fast f z = 0 ∧ differential p slow s z = 0 from
      ⟨fun l => ⟨congrArg Prod.fst l,congrArg Prod.snd l⟩,fun l => Prod.ext l.1 l.2⟩).trans
        (and_congr differential_zero differential_zero)

end
end EPI.Incidence.Coble.Transverse
