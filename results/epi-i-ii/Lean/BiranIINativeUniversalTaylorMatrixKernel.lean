import BiranIINativeUniversalTaylorJetMatrix
import BiranIINativeEtaleMarkedTaylorScalarExtension

/-! Compare one row of the universal Taylor matrix with the literal marked
power in the scalar-changed étale chart. This is the exact weighted jet
evaluation on a finite tuple of coefficient functions. It includes
zero multiplicities without imposing a fake evaluation condition. -/
namespace BiranII.NativeUniversalTaylorMatrixKernel
open MvPolynomial UniversalEtaleTaylorRing UniversalEtaleTaylor
open NativeAffineMarkParameterRing NativeUniversalTaylorJetMatrix
open NativeEtaleMarkedTaylorScalarExtension
set_option autoImplicit false
noncomputable section
universe u
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable {ι J : Type u} [Fintype J]

theorem weighted_exponent_row (n : ℕ) (m : Fin 2 →₀ ℕ) (hm : m.degree < n) :
    ∃ (t : Fin n) (j : Fin (t.val+1)),
      EPI.PolynomialJet.index j.val j.rev.val = m := by
  let t : Fin n := ⟨m.degree,hm⟩
  have hd := EPI.PolynomialJet.degree_eq m
  let j : Fin (t.val+1) := ⟨m 0,by change m 0 < m.degree + 1; omega⟩
  have hrev : j.rev.val = m 1 := by
    rw [Fin.val_rev]
    dsimp [j,t]
    omega
  refine ⟨t,j,?_⟩
  change EPI.PolynomialJet.index (m 0) j.rev.val = m
  rw [hrev,EPI.PolynomialJet.index_eta]

theorem actual_specialized_weighted_taylor_matrix_kernel
    (A : ι → CommAlgCat.{u} k) (B : ι → CommAlgCat.{u} F)
    (φ : ∀ i, MvPolynomial (Fin 2) k →+* A i) (hφ : ∀ i, (φ i).Etale)
    (φF : ∀ i, MvPolynomial (Fin 2) F →+* B i) (hφF : ∀ i, (φF i).Etale)
    (a : ∀ i, A i →+* B i)
    (hφa : ∀ i, (a i).comp (φ i) = (φF i).comp (MvPolynomial.map (algebraMap k F)))
    (hConst : ∀ i c, φF i (MvPolynomial.C c) = algebraMap F (B i) c)
    (r : ∀ i, B i →+* F) (p : ι → F × F)
    (hp : ∀ i, (r i).comp (φF i) = MvPolynomial.eval (EPIOneMarkedRees.markCoordinate (p i)))
    (q : ∀ i, A i →ₐ[k] F) (hq : ∀ i, (r i).comp (a i) = (q i).toRingHom)
    (w : ι → ℕ) (f : ∀ i, J → A i) (x : J → F) :
    Matrix.mulVec ((universalTaylorJetMatrix A φ hφ w f).map (parameterPoint A q).toRingHom) x = 0 ↔
      ∀ i, (∑ j : J, algebraMap F (B i) (x j) * a i (f i j)) ∈ (RingHom.ker (r i))^(w i) := by
  classical
  let M : Matrix (JetRow w) J F :=
    (universalTaylorJetMatrix A φ hφ w f).map (parameterPoint A q).toRingHom
  let y (i : ι) : B i := ∑ j : J, algebraMap F (B i) (x j) * a i (f i j)
  have hLocal (i : ι) (hi : w i ≠ 0) :
      (∀ (t : Fin (w i)) (j : Fin (t.val+1)),
        M.mulVec x (⟨i,t,j⟩ : JetRow w) = 0) ↔
      y i ∈ (RingHom.ker (r i))^(w i) := by
    obtain ⟨e,he,hcoeff⟩ := actual_scalar_extension_marked_taylor_coefficients
      (algebraMap k F) (φ i) (hφ i) (φF i) (hφF i) (a i) (hφa i) (r i) (p i) (hp i) (w i) hi
    let T : B i →+* Truncated F (w i) := e.toRingHom.comp (Ideal.Quotient.mk _)
    have hScal (c : F) : T (algebraMap F (B i) c) = algebraMap F (Truncated F (w i)) c := by
      change e (Ideal.Quotient.mk _ (algebraMap F (B i) c)) = Ideal.Quotient.mk _ (MvPolynomial.C c)
      rw [← hConst i c,he,EPI.PolynomialJet.shift_C]
    have hRead (t : Fin (w i)) (j : Fin (t.val+1)) :
        M.mulVec x (⟨i,t,j⟩ : JetRow w) =
          truncatedCoeff F (w i) (EPI.PolynomialJet.index j.val j.rev.val)
            (rowExponent_lt (⟨i,t,j⟩ : JetRow w)) (T (y i)) := by
      let b : JetRow w := ⟨i,t,j⟩
      let l : Truncated F (w i) →ₗ[F] F :=
        truncatedCoeff F (w i) (rowExponent b) (rowExponent_lt b)
      have hEntry (c : J) : M b c = l (T (a i (f i c))) := by
        change parameterPoint A q (parameterInclusion A i
          (truncatedCoeff (A i) (w i) (rowExponent b) (rowExponent_lt b)
            (universalEtaleTaylor (φ i) (hφ i) (w i) hi (f i c)))) = _
        rw [parameterPoint_inclusion]
        exact ((hcoeff (rowExponent b) (rowExponent_lt b) (f i c)).trans
          (RingHom.congr_fun (hq i) _)).symm
      change M.mulVec x b =
        l (T (∑ c : J, algebraMap F (B i) (x c) * a i (f i c)))
      calc
        M.mulVec x b = ∑ c : J, M b c * x c :=
          Matrix.mulVec_apply_eq_sum M x b
        _ = ∑ c : J, l (T (algebraMap F (B i) (x c) * a i (f i c))) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          calc
            M b c * x c = l (T (a i (f i c))) * x c :=
              congrArg (fun z : F => z * x c) (hEntry c)
            _ = l (x c • T (a i (f i c))) := by
              rw [map_smul, smul_eq_mul, mul_comm]
            _ = l (T (algebraMap F (B i) (x c) * a i (f i c))) := by
              apply congrArg (fun z : Truncated F (w i) => l z)
              rw [T.map_mul,hScal]
              exact Algebra.smul_def (R := F) (A := Truncated F (w i))
                (x c) (T (a i (f i c)))
        _ = l (T (∑ c : J, algebraMap F (B i) (x c) * a i (f i c))) := by
          rw [map_sum T,map_sum l]
    rw [← marked_quotient_taylor_vanishing (r i) (w i) e (y i)]
    constructor
    · intro h m hm
      obtain ⟨t,j,hj⟩ := weighted_exponent_row (w i) m hm
      subst m
      exact (hRead t j).symm.trans (h t j)
    · intro h t j
      exact (hRead t j).trans (h _ _)
  constructor
  · intro h i
    by_cases hi : w i = 0
    · simp [hi]
    · apply (hLocal i hi).mp
      intro t j
      exact congrFun h (⟨i,t,j⟩ : JetRow w)
  · intro h
    funext b
    exact (hLocal b.1 (rowWeight_ne_zero b)).mpr (h b.1) b.2.1 b.2.2
end
end BiranII.NativeUniversalTaylorMatrixKernel
