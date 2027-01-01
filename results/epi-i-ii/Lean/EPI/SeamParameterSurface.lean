import EPI.SeamNormalBasePointwise

/-! The reduced plane curve on the simultaneous principal open, with its proposed inverse parameter. -/
namespace EPI.Incidence.Coble.ParameterOpen
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open MvPolynomial Image EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.PlaneBlowup
variable {K A B : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {z w : Fin 2 → K} {a : K}

structure Piece (K : Type*) [Field K] where
  eqn : H 2 K
  t : H 2 K
  d : H 2 K
  b : H 2 K
  den : Polynomial K
  num : Fin 2 → Polynomial K

variable (G : Piece K)

abbrev PlaneRing (G : Piece K) := H 2 K ⧸ Ideal.span {G.eqn}
def cut (G : Piece K) : PlaneRing G := Ideal.Quotient.mk _ (G.t * G.d)
abbrev Surface (G : Piece K) := Localization.Away (cut G)

def project (G : Piece K) : H 2 K →ₐ[K] Surface G :=
  (IsScalarTower.toAlgHom K (PlaneRing G) (Surface G)).comp (Ideal.Quotient.mkₐ _ _)

theorem relation : project G G.eqn = 0 := by
  have h : Ideal.Quotient.mkₐ K (Ideal.span {G.eqn}) G.eqn = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [project,AlgHom.comp_apply,h,map_zero]

theorem cut_unit : IsUnit (project G G.t * project G G.d) := by
  rw [← map_mul]
  exact IsLocalization.Away.algebraMap_isUnit (cut G)

theorem t_unit : IsUnit (project G G.t) := isUnit_of_mul_isUnit_left (cut_unit G)

theorem d_unit : IsUnit (project G G.d) := isUnit_of_mul_isUnit_right (cut_unit G)

def coordinate (G : Piece K) : Surface G := (↑(d_unit G).unit⁻¹ : Surface G) * project G G.b

theorem read : project G G.d * coordinate G = project G G.b := by
  rw [coordinate,← mul_assoc,show project G G.d * (↑(d_unit G).unit⁻¹ : Surface G) = 1 from
    (d_unit G).unit.mul_inv,one_mul]
end
end EPI.Incidence.Coble.ParameterOpen
