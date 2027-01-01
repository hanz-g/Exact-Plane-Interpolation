import BiranIIOriginalPointedCoordinateRoster

/-! The entire marked graph equality on the actual common parameter has
the literal Γ readback x_a=(image of t)(image of q_a). No assumption that
Γ is a domain until the actual pointed affine shrink has been chosen. -/
namespace BiranII.OriginalPointedCoordinateRosterGamma
open AlgebraicGeometry CategoryTheory
open BiranII.PointedEtaleGraphRoster BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalPointedCoordinateRoster
set_option autoImplicit false
noncomputable section
universe u

def originalRosterSpecTopReadback {R : CommRingCat.{u}} {S : Scheme.{u}}
    (f : S ⟶ Spec R) : R ⟶ Γ(S, ⊤) :=
  (Scheme.ΓSpecIso R).inv ≫ f.appTop

private theorem original_roster_top_readback_comp_SpecMap
    {R T : CommRingCat.{u}} {S : Scheme.{u}} (f : S ⟶ Spec T) (g : R ⟶ T) :
    originalRosterSpecTopReadback (f ≫ Spec.map g) = g ≫ originalRosterSpecTopReadback f := by
  change (Scheme.ΓSpecIso R).inv ≫ (f ≫ Spec.map g).appTop =
    g ≫ ((Scheme.ΓSpecIso T).inv ≫ f.appTop)
  exact (congrArg ((Scheme.ΓSpecIso R).inv ≫ ·)
    (Scheme.Hom.comp_appTop f (Spec.map g))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f.appTop) (Scheme.ΓSpecIso_inv_naturality g).symm).trans
          (Category.assoc _ _ _)))

variable {k : Type u} [Field k] {n : ℕ}
variable (A : Fin n → Type u) [∀ j, CommRing (A j)] [∀ j, Algebra k (A j)]
variable (coord : ∀ j, MvPolynomial (Fin 2) k →ₐ[k] A j)
variable (evalAtMark : ∀ j, A j →ₐ[k] k) (direction : Fin n → Fin 2 → k)
variable (atOrigin : ∀ j (axis : Fin 2), evalAtMark j (coord j (MvPolynomial.X axis)) = 0)
variable [∀ j, Etale (Spec.map (CommRingCat.ofHom (coord j).toRingHom))]

local notation "P" => originalCommonCoordinateRoster A coord evalAtMark direction atOrigin
private abbrev originalCommonRosterScheme : Scheme.{u} :=
  (P).cover.obj

local notation "S" => originalCommonRosterScheme A coord evalAtMark direction atOrigin

def originalCommonParameterCoeff : Polynomial k →+* Γ(S, ⊤) :=
  (originalRosterSpecTopReadback (P).cover.base).hom

def originalCommonChartCoeff (j : Fin n) : A j →+* Γ(S, ⊤) :=
  (originalRosterSpecTopReadback (originalCommonToCoordinateChart A coord evalAtMark direction atOrigin j)).hom

theorem original_common_whole_graph_top_ring (j : Fin n) :
    (originalCommonChartCoeff A coord evalAtMark direction atOrigin j).comp (coord j).toRingHom =
      (originalCommonParameterCoeff A coord evalAtMark direction atOrigin).comp
        (coordinateGraphRing (direction j)) := by
  let chart := originalCommonToCoordinateChart A coord evalAtMark direction atOrigin j
  let base := (P).cover.base
  let c := CommRingCat.ofHom (coord j).toRingHom
  let g := CommRingCat.ofHom (coordinateGraphRing (direction j))
  have h : chart ≫ Spec.map c = base ≫ Spec.map g :=
    original_common_projection_whole_coordinate_graph A coord evalAtMark direction atOrigin j
  have hΓ : c ≫ originalRosterSpecTopReadback chart = g ≫ originalRosterSpecTopReadback base :=
    (original_roster_top_readback_comp_SpecMap chart c).symm.trans
      ((congrArg (fun b : S ⟶ Spec (.of (MvPolynomial (Fin 2) k)) =>
        originalRosterSpecTopReadback b) h).trans
        (original_roster_top_readback_comp_SpecMap base g))
  exact congrArg (fun b : CommRingCat.of (MvPolynomial (Fin 2) k) ⟶ Γ(S, ⊤) => b.hom) hΓ

theorem original_common_chart_scaled_coordinate (j : Fin n) (axis : Fin 2) :
    originalCommonChartCoeff A coord evalAtMark direction atOrigin j (coord j (MvPolynomial.X axis)) =
      originalCommonParameterCoeff A coord evalAtMark direction atOrigin (Polynomial.C (direction j axis)) *
      originalCommonParameterCoeff A coord evalAtMark direction atOrigin Polynomial.X := by
  let a := originalCommonChartCoeff A coord evalAtMark direction atOrigin j
  let b := originalCommonParameterCoeff A coord evalAtMark direction atOrigin
  have h : a (coord j (MvPolynomial.X axis)) =
      b (coordinateGraphRing (direction j) (MvPolynomial.X axis)) :=
    RingHom.congr_fun (original_common_whole_graph_top_ring A coord evalAtMark direction atOrigin j)
      (MvPolynomial.X axis)
  change a (coord j (MvPolynomial.X axis)) = b (Polynomial.C (direction j axis)) * b Polynomial.X
  exact h.trans ((congrArg b (coordinate_graph_ring_X (direction j) axis)).trans (map_mul b _ _))

end
end BiranII.OriginalPointedCoordinateRosterGamma
