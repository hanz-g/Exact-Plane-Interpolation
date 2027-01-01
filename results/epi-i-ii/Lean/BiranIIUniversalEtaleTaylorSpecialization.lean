import BiranIIUniversalEtaleTaylor

/-! Specialization of the same universal nilpotent Taylor ring at every
actual ring-valued mark. Low-order coefficients specialize through the
literal coefficient homomorphism, and étale uniqueness identifies the
specialized Taylor with any independently realized marked thickening. -/
namespace BiranII.UniversalEtaleTaylorSpecialization
open MvPolynomial UniversalEtaleTaylorRing UniversalEtaleTaylor
set_option autoImplicit false
noncomputable section
universe u
variable {k A F : Type u} [CommRing k] [CommRing A] [CommRing F]

def truncatedMap (q : A →+* F) (n : ℕ) : Truncated A n →+* Truncated F n :=
  Ideal.quotientMap _ (MvPolynomial.map q) (by
    intro p hp
    change MvPolynomial.map q p ∈ (EpsIdeal F)^n
    apply (mem_pow_idealOfVars_iff' n _).mpr
    intro m hm
    rw [MvPolynomial.coeff_map,(mem_pow_idealOfVars_iff' n p).mp hp m hm,map_zero])

theorem truncatedMap_mk (q : A →+* F) (n : ℕ) (p : MvPolynomial (Fin 2) A) :
    truncatedMap q n (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map q p) := rfl

theorem augmentation_truncatedMap (q : A →+* F) (n : ℕ) (hn : n ≠ 0) :
    (augmentation F n hn).comp (truncatedMap q n) = q.comp (augmentation A n hn) := by
  apply RingHom.ext
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  change augmentation F n hn (truncatedMap q n (Ideal.Quotient.mk _ p)) =
    q (augmentation A n hn (Ideal.Quotient.mk _ p))
  rw [truncatedMap_mk,augmentation_mk,augmentation_mk,MvPolynomial.coeff_map]

theorem truncatedCoeff_truncatedMap (q : A →+* F) (n : ℕ) (m : Fin 2 →₀ ℕ)
    (hm : m.degree < n) (z : Truncated A n) :
    truncatedCoeff F n m hm (truncatedMap q n z) = q (truncatedCoeff A n m hm z) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [truncatedMap_mk,truncatedCoeff_mk,truncatedCoeff_mk,MvPolynomial.coeff_map]

theorem universalEtaleTaylor_specializes
    (φ : MvPolynomial (Fin 2) k →+* A) (hφ : φ.Etale)
    (q : A →+* F) (n : ℕ) (hn : n ≠ 0)
    (S : A →+* Truncated F n)
    (hS : (augmentation F n hn).comp S = q)
    (hShift : S.comp φ = (truncatedMap q n).comp (shiftedCoordinateMap φ n)) :
    (truncatedMap q n).comp (universalEtaleTaylor φ hφ n hn) = S := by
  let P := MvPolynomial (Fin 2) k
  let _ : Algebra P A := φ.toAlgebra
  let _ : Algebra P F := (q.comp φ).toAlgebra
  let _ : Algebra P (Truncated F n) :=
    ((truncatedMap q n).comp (shiftedCoordinateMap φ n)).toAlgebra
  let _ : Algebra.Etale P A := hφ
  have hAug : (augmentation F n hn).comp
      ((truncatedMap q n).comp (shiftedCoordinateMap φ n)) = q.comp φ := by
    rw [← RingHom.comp_assoc,augmentation_truncatedMap,RingHom.comp_assoc,
      augmentation_shiftedCoordinateMap]
  let a : Truncated F n →ₐ[P] F :=
    { toRingHom := augmentation F n hn
      commutes' := RingHom.congr_fun hAug }
  let Su : A →ₐ[P] Truncated F n :=
    { toRingHom := S
      commutes' := RingHom.congr_fun hShift }
  let T := universalEtaleTaylor φ hφ n hn
  have hT := universalEtaleTaylor_spec φ hφ n hn
  have hTc : ((truncatedMap q n).comp T).comp φ =
      (truncatedMap q n).comp (shiftedCoordinateMap φ n) := by
    rw [RingHom.comp_assoc,hT.2]
  let Tu : A →ₐ[P] Truncated F n :=
    { toRingHom := (truncatedMap q n).comp T
      commutes' := RingHom.congr_fun hTc }
  have hnil : IsNilpotent (RingHom.ker a.toRingHom) := ⟨n,augmentation_ker_pow F n hn⟩
  have hEq : Tu = Su := by
    apply Algebra.FormallyUnramified.lift_unique' a hnil
    apply AlgHom.ext
    intro x
    change augmentation F n hn (truncatedMap q n (T x)) = augmentation F n hn (S x)
    calc
      _ = q (augmentation A n hn (T x)) := RingHom.congr_fun (augmentation_truncatedMap q n hn) (T x)
      _ = q x := congrArg q (RingHom.congr_fun hT.1 x)
      _ = _ := (RingHom.congr_fun hS x).symm
  exact congrArg AlgHom.toRingHom hEq

theorem actual_marked_taylor_coefficient
    (φ : MvPolynomial (Fin 2) k →+* A) (hφ : φ.Etale)
    (q : A →+* F) (n : ℕ) (hn : n ≠ 0)
    (S : A →+* Truncated F n)
    (hS : (augmentation F n hn).comp S = q)
    (hShift : S.comp φ = (truncatedMap q n).comp (shiftedCoordinateMap φ n))
    (m : Fin 2 →₀ ℕ) (hm : m.degree < n) (f : A) :
    truncatedCoeff F n m hm (S f) =
      q (truncatedCoeff A n m hm (universalEtaleTaylor φ hφ n hn f)) := by
  have h := RingHom.congr_fun (universalEtaleTaylor_specializes φ hφ q n hn S hS hShift) f
  rw [← h]
  exact truncatedCoeff_truncatedMap q n m hm _
end
end BiranII.UniversalEtaleTaylorSpecialization
