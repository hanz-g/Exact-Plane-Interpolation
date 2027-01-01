import EPI.RigidityCenter

/-! At the central fiber the additional slope does not enlarge the kernel. This gives a ten-dimensional upper bound on the cokernel. -/
namespace EPI.Incidence.Coble.Rigidity
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {z z' : Cols → K}

variable [CharZero K]

theorem reduce_inj (v : s.sites = site (point e)) (a : Nodal (point e) s.sextic)
    (t : Aligned (point e) (direction s.velocity s.sextic)) : Function.Injective (reduce s) := by
  intro z₁ z₂ l
  have u : stack z₁.val = stack z₂.val := by
    rw [← entries_eq v a t,← entries_eq v a t,l]
  apply Subtype.ext
  funext k
  rcases k with i|⟨i,k⟩|i
  · fin_cases i
    · exact congrArg Prod.fst l
    exact (dropped v a t z₁).trans (dropped v a t z₂).symm
  · have b := congrFun u i.succ
    simp only [stack,Fin.cases_succ,inflate] at b
    have d := congrArg (pack (sizesW i)) b
    rw [pack_unpack,pack_unpack] at d
    exact congrFun d k
  exact congrFun (congrArg (fun t : Fixed s.sites => t.2.2) l) i

theorem central_bound [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (v : s.sites = site (point e)) (b : s.sextic = affine F)
    (a : Aligned (point e) (direction s.velocity s.sextic)) :
    finrank K (LinearMap.ker (operator s 0)) ≤ 1353 := by
  have d : Nodal (point e) s.sextic := b.symm ▸ Seam.node e l
  have t : LinearMap.range (reduce s) ≤
      LinearMap.ker (fixedMap s.sites s.sextic (direction s.velocity s.sextic)) := by
    rintro _ ⟨z,rfl⟩
    exact reduced v d a z
  have p := Submodule.finrank_mono t
  rw [LinearMap.finrank_range_of_inj (reduce_inj v d a),v,b] at p
  rw [b] at a
  rwa [fixed_kernel e l a] at p

theorem special_rank [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (v : s.sites = site (point e)) (b : s.sextic = affine F)
    (a : Aligned (point e) (direction s.velocity s.sextic)) :
    9726 ≤ finrank K (LinearMap.range (operator s 0)) := by
  have d := central_bound e l v b a
  have k := (operator s 0).finrank_range_add_finrank_ker
  rw [finrank_pi,num_cols] at k
  omega

end
end EPI.Incidence.Coble.Rigidity
