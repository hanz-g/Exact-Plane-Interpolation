import BiranIIEtalePoint
import BiranIIInverseChart
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Tactic.FinCases

/-! The literal étale polynomial chart of the actual surface supplies
the two-coordinate Taylor calculus used by the all-degree collision
theorem. Lift over the genuine polynomial ring via formal étaleness;
the specified two axes, not a different pair of formal coordinates,
are preserved. -/
namespace BiranII.NativeOriginalEtaleCollisionFrame
set_option autoImplicit false
noncomputable section
universe u

theorem actual_etale_coordinates_of_ringHom_etale
    {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (φ : MvPolynomial (Fin 2) k →ₐ[k] A) (hφ : φ.toRingHom.Etale) :
    etaleCoordinates k (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) := by
  classical
  intro B C _ _ _ _ π hsurj hsq p b c hb hc
  let P := MvPolynomial (Fin 2) k
  let q : P →ₐ[k] B := MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then b else c)
  have hq₀ : q (MvPolynomial.X 0) = b :=
    (MvPolynomial.aeval_X (R := k) (fun i : Fin 2 => if i = 0 then b else c) (0 : Fin 2)).trans
      (ite_eq_left rfl)
  have hq₁ : q (MvPolynomial.X 1) = c :=
    (MvPolynomial.aeval_X (R := k) (fun i : Fin 2 => if i = 0 then b else c) (1 : Fin 2)).trans
      (ite_eq_right (by decide : (1 : Fin 2) ≠ 0))
  have hComp : π.comp q = p.comp φ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg π hq₀).trans hb
    · exact (congrArg π hq₁).trans hc
  let _ : Algebra P A := φ.toRingHom.toAlgebra
  let _ : Algebra P B := q.toRingHom.toAlgebra
  let _ : Algebra P C := (p.comp φ).toRingHom.toAlgebra
  let _ : Algebra.Etale P A := hφ
  let π' : B →ₐ[P] C :=
    { toRingHom := π.toRingHom
      commutes' := fun z => AlgHom.congr_fun hComp z }
  let p' : A →ₐ[P] C :=
    { toRingHom := p.toRingHom
      commutes' := fun _ => rfl }
  have hSurj' : Function.Surjective π' := hsurj
  have hNil : IsNilpotent (RingHom.ker π'.toRingHom) := by
    refine ⟨2,?_⟩
    rw [pow_two]
    change _ = (⊥ : Ideal B)
    apply le_antisymm _ bot_le
    apply Ideal.mul_le.mpr
    intro x hx y hy
    exact Ideal.mem_bot.mpr (hsq x y (RingHom.mem_ker.mp hx) (RingHom.mem_ker.mp hy))
  let T : A →ₐ[P] B := Algebra.FormallySmooth.liftOfSurjective p' π' hSurj' hNil
  have hT : π'.comp T = p' :=
    Algebra.FormallySmooth.comp_liftOfSurjective p' π' hSurj' hNil
  let f : A →ₐ[k] B :=
    { toRingHom := T.toRingHom
      commutes' := by
        intro z
        have h := T.commutes (MvPolynomial.C z : P)
        change T (φ (MvPolynomial.C z)) = q (MvPolynomial.C z) at h
        exact ((congrArg T (MvPolynomial.algHom_C φ z)).symm.trans h).trans
          (MvPolynomial.algHom_C q z) }
  have hfbase : ∀ a, π (f a) = p a := fun a => AlgHom.congr_fun hT a
  have hfc (z : P) : f (φ z) = q z := T.commutes z
  have hf₀ : f (φ (MvPolynomial.X 0)) = b := (hfc _).trans hq₀
  have hf₁ : f (φ (MvPolynomial.X 1)) = c := (hfc _).trans hq₁
  refine ⟨f,⟨hfbase,hf₀,hf₁⟩,?_⟩
  intro g hg
  have hG : g.comp φ = q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact hg.2.1.trans hq₀.symm
    · exact hg.2.2.trans hq₁.symm
  let G : A →ₐ[P] B :=
    { toRingHom := g.toRingHom
      commutes' := fun z => AlgHom.congr_fun hG z }
  have he : G = T := by
    apply Algebra.FormallyUnramified.lift_unique' π' hNil
    apply AlgHom.ext
    intro a
    exact (hg.1 a).trans (hfbase a).symm
  apply AlgHom.ext
  intro a
  exact AlgHom.congr_fun he a

theorem actual_native_etale_collision_frame
    {k A : Type u} [Field k] [IsAlgClosed k] [Uncountable k]
    [CommRing A] [Algebra k A] [IsDomain A] [Algebra.FiniteType k A]
    (φ : MvPolynomial (Fin 2) k →ₐ[k] A) (hφ : φ.toRingHom.Etale) :
    ∃ T : Frame k A,
      T.x = φ (MvPolynomial.X 0) ∧ T.y = φ (MvPolynomial.X 1) ∧
      ∀ q : A →ₐ[k] k, cotangentSpan T q := by
  obtain ⟨c,hx,hy⟩ := chart_of_etale (actual_etale_coordinates_of_ringHom_etale φ hφ)
  let ev : (A →ₐ[k] k) → A →ₐ[k] k := id
  have sep : ∀ a : A, (∀ z, ev z a = 0) → a = 0 :=
    fun a h => affine_separates a h
  let T := toFrame c ev sep
  exact ⟨T,hx,hy,fun r => local_span c ev sep r⟩

end
end BiranII.NativeOriginalEtaleCollisionFrame
