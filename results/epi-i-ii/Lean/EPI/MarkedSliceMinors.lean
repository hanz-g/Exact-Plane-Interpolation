import EPI.MarkedSliceDifferential

/-! Maximal minors generate an ideal over an arbitrary commutative ring. Determinants of all linear combinations of rows belong to this same ideal. -/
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
variable {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

def maximal (D : Matrix κ ι A) : Ideal A :=
  Ideal.span (Set.range fun s : ι → κ => (D.submatrix s id).det)

theorem combine (D : Matrix κ ι A) (L : Matrix ι κ A) : (L*D).det ∈ maximal D := by
  classical
  let g := (Matrix.detRowAlternating (n:=ι) (R:=A)).toMultilinearMap
  let u := fun i j => L i j • D j
  have b : (L*D).det = g (fun i => ∑ j, u i j) := by
    change g (L*D) = _
    congr 1
    funext i k
    simp [Matrix.mul_apply,u,Finset.sum_apply]
  rw [b,g.map_sum (α:=fun _ => κ) u]
  apply Ideal.sum_mem
  intro s _
  change g (fun i => L i (s i) • (D.submatrix s id) i) ∈ maximal D
  rw [g.map_smul_univ (fun i => L i (s i)) (D.submatrix s id)]
  exact (maximal D).smul_mem _ (Ideal.subset_span ⟨s,rfl⟩)

omit [Fintype ι] [DecidableEq ι] in
theorem mulVec_mem {J : Ideal A} {x : κ → A} (r : ∀ i, x i ∈ J)
    (M : Matrix ι κ A) (i : ι) : (M *ᵥ x) i ∈ J :=
  Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (r j)

omit [Fintype κ] in
theorem maximal_le (D : Matrix κ ι A) (z : ι → A) (i : ι) (u : IsUnit (z i))
    {J : Ideal A} (h : ∀ j, (D *ᵥ z) j ∈ J) : maximal D ≤ J := by
  apply Ideal.span_le.mpr
  rintro _ ⟨s,rfl⟩
  let M := D.submatrix s id
  have y : ∀ k, (M *ᵥ z) k ∈ J := fun k => h (s k)
  have w := mulVec_mem y M.adjugate i
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at w
  obtain ⟨a,p⟩ := isUnit_iff_exists_inv.mp u
  have k := Ideal.mul_mem_right a J w
  rwa [mul_assoc,p,mul_one] at k

theorem trace_det (M : Matrix ι ι A) (i : ι) (z : ι → A) :
    (M.updateCol i (M *ᵥ z)).det = z i * M.det := by
  have r : M *ᵥ z = fun k => ∑ j, z j • M k j := by
    funext k
    simp [mulVec,dotProduct,mul_comm]
  rw [r,det_updateCol_sum,smul_eq_mul]

theorem one_column (M : Matrix ι ι A) (i : ι) (z : ι → A)
    (h : ∀ x, x i = 0 → M *ᵥ x = x) :
    z i * M.det = (M *ᵥ z) i := by
  have g : M.updateCol i (M *ᵥ z) = (1 : Matrix ι ι A).updateCol i (M *ᵥ z) := by
    ext j k
    by_cases t : k = i
    · subst k
      simp
    rw [updateCol_ne t,updateCol_ne t]
    have w := h (Pi.single k 1) (Pi.single_eq_of_ne (Ne.symm t) _)
    rw [mulVec_single_one] at w
    have y := mulVec_single_one (1 : Matrix ι ι A) k
    rw [one_mulVec] at y
    exact congrFun (w.trans y) j
  have q := trace_det (1 : Matrix ι ι A) i (M *ᵥ z)
  rw [one_mulVec,det_one,mul_one] at q
  rw [← trace_det,g,q]

end
end EPI.Incidence.Coble.MarkedSlice
