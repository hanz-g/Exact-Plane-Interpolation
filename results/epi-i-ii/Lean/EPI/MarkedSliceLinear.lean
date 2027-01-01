import EPI.FastCurvePair

/-! A residue isomorphism of two free modules stays invertible over a nilpotent thickening. The two index sets can be different. -/
namespace EPI.Incidence.Coble.MarkedSlice
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Germ
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {ρ : A →+* K} {al : K →+* A} {H : Germ.Chart} {k : Ten × Fin 2}
variable {W W' : Variables → A} {Z : Variables → K} {τ : Fin 4 ↪ Ten}

structure Thick (ρ : A →+* K) (al : K →+* A) : Prop where
  split : ∀ x, ρ (al x) = x
  nil : IsNilpotent (RingHom.ker ρ)

theorem Thick.unit (t : Thick ρ al) (x : A) (a : ρ x ≠ 0) : IsUnit x := by
  have u : 1 - x * al (ρ x)⁻¹ ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker,map_sub,map_mul,t.split,map_one,mul_inv_cancel₀ a,sub_self]
  have b : IsNilpotent (1 - x * al (ρ x)⁻¹) := by
    obtain ⟨n,h⟩ := t.nil
    have z := Ideal.pow_mem_pow u n
    rw [h] at z
    exact ⟨n,z⟩
  have m := b.isUnit_one_sub
  rw [sub_sub_cancel] at m
  exact isUnit_of_mul_isUnit_left m

variable {κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem square_lift (D : (ι → A) →ₗ[A] (ι → A)) (E : (ι → K) →ₗ[K] (ι → K))
    (g : ∀ x, ρ ∘ D x = E (ρ ∘ x)) (h : Function.Surjective E)
    (u : ∀ x, ρ x ≠ 0 → IsUnit x) : Function.Bijective D := by
  classical
  let M := LinearMap.toMatrix' D
  let N := LinearMap.toMatrix' E
  have q : ρ.mapMatrix M = N := by
    ext i j
    change ρ (LinearMap.toMatrix' D i j) = LinearMap.toMatrix' E i j
    rw [LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply]
    have b := g (Pi.single j 1)
    rw [Rigidity.single_map] at b
    exact congrFun b i
  have l : IsUnit N := Matrix.mulVec_surjective_iff_isUnit.mp
    (show Function.Surjective N.mulVec by
      rwa [show N.mulVec = E from funext (LinearMap.toMatrix'_mulVec E)])
  have z : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply u
    rw [RingHom.map_det,q]
    exact ((Matrix.isUnit_iff_isUnit_det N).mp l).ne_zero
  have c : Function.Bijective M.mulVec :=
    ⟨Matrix.mulVec_injective_of_isUnit z,Matrix.mulVec_surjective_iff_isUnit.mpr z⟩
  rwa [show M.mulVec = D from funext (LinearMap.toMatrix'_mulVec D)] at c

theorem linear_lift (D : (ι → A) →ₗ[A] (κ → A)) (E : (ι → K) →ₗ[K] (κ → K))
    (g : ∀ x, ρ ∘ D x = E (ρ ∘ x)) (h : Function.Bijective E)
    (u : ∀ x, ρ x ≠ 0 → IsUnit x) : Function.Bijective D := by
  have d := (LinearEquiv.ofBijective E h).finrank_eq
  rw [finrank_pi,finrank_pi] at d
  let e := Fintype.equivOfCardEq d
  let f := LinearEquiv.funCongrLeft A A e
  let l := LinearEquiv.funCongrLeft K K e
  have z := square_lift (f.toLinearMap.comp D) (l.toLinearMap.comp E)
    (ρ:=ρ) (fun x => funext fun i => congrFun (g x) (e i)) (l.surjective.comp h.2) u
  refine ⟨fun x y b => z.1 (congrArg f b),fun y => ?_⟩
  obtain ⟨x,p⟩ := z.2 (f y)
  exact ⟨x,f.injective p⟩

end
end EPI.Incidence.Coble.MarkedSlice
