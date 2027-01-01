import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Actual jets at a split étale marked point. Unlike the earlier
selected-chart lemma, no global equality J=I.map φ is necessary:
other étale sheets away from the selected marked residue do not affect
its nilpotent thickening. The inverse is the genuine unique étale lift
through the selected residue quotient. -/
namespace BiranII.EtaleMarkedPowerWithoutGlobalImage
open Algebra
set_option autoImplicit false
noncomputable section
universe u
theorem actual_etale_marked_power_without_global_image
    {P B C : Type u} [CommRing P] [CommRing B] [CommRing C]
    (φ : P →+* B) (hφ : φ.Etale) (q : P →+* C) (r : B →+* C)
    (hq : Function.Surjective q) (hqr : r.comp φ = q)
    (n : ℕ) (hn : n ≠ 0) :
    ∃ e : (P ⧸ (RingHom.ker q)^n) ≃+* (B ⧸ (RingHom.ker r)^n),
      ∀ x : P, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (φ x) := by
  let _ : Algebra P B := φ.toAlgebra
  let _ : Algebra P C := q.toAlgebra
  let _ : Algebra.Etale P B := hφ
  let I := RingHom.ker q
  let J := RingHom.ker r
  let qA : P →ₐ[P] C := Algebra.ofId P C
  let rA : B →ₐ[P] C := { toRingHom := r, commutes' := RingHom.congr_fun hqr }
  have hI : I^n ≤ I := Ideal.pow_le_self hn
  have hJ : J^n ≤ J := Ideal.pow_le_self hn
  let pN : P ⧸ I^n →ₐ[P] C :=
    Ideal.Quotient.liftₐ _ qA (fun _ hx => hI hx)
  let bN : B ⧸ J^n →ₐ[P] C :=
    Ideal.Quotient.liftₐ _ rA (fun _ hx => hJ hx)
  have hPN : (RingHom.ker pN.toRingHom)^n = ⊥ := by
    change (RingHom.ker (Ideal.Quotient.lift (I^n) q hI))^n = _
    rw [Ideal.ker_quotient_lift,← Ideal.map_pow,Ideal.map_quotient_self]
  have hBN : (RingHom.ker bN.toRingHom)^n = ⊥ := by
    change (RingHom.ker (Ideal.Quotient.lift (J^n) r hJ))^n = _
    rw [Ideal.ker_quotient_lift,← Ideal.map_pow,Ideal.map_quotient_self]
  have hPsurj : Function.Surjective pN := by
    intro c
    obtain ⟨x,rfl⟩ := hq c
    exact ⟨Ideal.Quotient.mk _ x,rfl⟩
  let γ := Algebra.FormallySmooth.liftOfSurjective rA pN hPsurj ⟨n,hPN⟩
  have hγ (x : B) : pN (γ x) = r x :=
    Algebra.FormallySmooth.liftOfSurjective_apply rA pN hPsurj ⟨n,hPN⟩ x
  have hφI : I.map φ ≤ J := Ideal.map_le_iff_le_comap.mpr (by
    intro x hx
    change r (φ x) = 0
    exact (RingHom.congr_fun hqr x).trans hx)
  have hφPow : (I^n).map φ ≤ J^n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hφI n
  let F : P ⧸ I^n →ₐ[P] B ⧸ J^n :=
    Ideal.quotientMapₐ _ (Algebra.ofId P B) (Ideal.map_le_iff_le_comap.mp hφPow)
  have hγJ : J.map γ.toRingHom ≤ RingHom.ker pN.toRingHom :=
    Ideal.map_le_iff_le_comap.mpr (by
      intro x hx
      change pN (γ x) = 0
      exact (hγ x).trans hx)
  have hγPow : (J^n).map γ.toRingHom ≤ ⊥ := by
    rw [Ideal.map_pow]
    exact (Ideal.pow_right_mono hγJ n).trans hPN.le
  let G : B ⧸ J^n →ₐ[P] P ⧸ I^n :=
    Ideal.Quotient.liftₐ _ γ (fun x hx => Ideal.mem_bot.mp (hγPow (Ideal.mem_map_of_mem _ hx)))
  have hGF : Function.LeftInverse G F := by
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    change γ (φ x) = Ideal.Quotient.mk (I^n) x
    exact γ.commutes x
  have hπ : bN.comp F = pN := by
    apply AlgHom.ext
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact RingHom.congr_fun hqr x
  have hEq : F.comp γ = Ideal.Quotient.mkₐ P (J^n) := by
    apply Algebra.FormallyUnramified.lift_unique' bN ⟨n,hBN⟩
    apply AlgHom.ext
    intro x
    change bN (F (γ x)) = r x
    change (bN.comp F) (γ x) = r x
    rw [hπ]
    exact hγ x
  have hFG : Function.RightInverse G F := by
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    change F (γ x) = Ideal.Quotient.mk (J^n) x
    exact AlgHom.congr_fun hEq x
  let e := RingEquiv.ofBijective F.toRingHom ⟨hGF.injective,hFG.surjective⟩
  exact ⟨e,fun _ => rfl⟩
end
end BiranII.EtaleMarkedPowerWithoutGlobalImage
