import EPI.SeamSplitBaseChange

/-! Exact descent of the binary factorizations and their scalar units to any reduced finite type base. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open MvPolynomial Bridge
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {n m : ℕ}
variable {P Q : Matrix2 K} {F G : Bin K} {e : FieldOfDefinition →+* K}
variable {v : Fin (11+1) → K} {f : Fin 11 → K} {c d : K}

variable {U : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}

variable [IsAlgClosed K] [Algebra K A] [Algebra.FiniteType K A] [IsReduced A]

theorem point_equal {a b : A} (t : ∀ ψ : A →ₐ[K] K, ψ a = ψ b) : a = b := by
  apply sub_eq_zero.mp
  exact point_zero (K:=K) fun ψ => by rw [map_sub,t,sub_self]

theorem point_bin (t : ∀ ψ : A →ₐ[K] K,
    MvPolynomial.map ψ.toRingHom S = MvPolynomial.map ψ.toRingHom T) : S = T := by
  ext i
  apply point_equal (K:=K)
  intro ψ
  have h := congrArg (fun p : Bin K => p.coeff i) (t ψ)
  rw [coeff_map,coeff_map] at h
  exact h

theorem of_points (t : ∀ ψ : A →ₐ[K] K,
    Separates (U.map ψ.toRingHom) (ψ.toRingHom ∘ r)
      (MvPolynomial.map ψ.toRingHom S) (MvPolynomial.map ψ.toRingHom T)) : Separates U r S T := by
  refine ⟨point_unit (K:=K) ?_,point_unit (K:=K) ?_,point_unit (K:=K) ?_,
    point_bin (K:=K) ?_,point_bin (K:=K) ?_⟩
  · intro ψ
    exact (U.map_det ψ.toRingHom) ▸ (t ψ).frame
  · intro ψ
    exact (pole_map U S ψ.toRingHom).symm ▸ (t ψ).pole_unit
  · intro ψ
    exact (zero_map U T ψ.toRingHom).symm ▸ (t ψ).zero_unit
  · intro ψ
    rw [inverse_map,map_mul,map_C,pole_map,binary_map]
    exact (t ψ).fast
  intro ψ
  rw [inverse_map,map_mul,map_C,map_X,zero_map]
  exact (t ψ).slow
end
end EPI.Incidence.Coble.SplitSections
