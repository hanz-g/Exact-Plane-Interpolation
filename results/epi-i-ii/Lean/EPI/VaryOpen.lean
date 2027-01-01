import EPI.VaryMoving

/-! All chart inequalities, the ordering of the marks and the product of finite branch parameters persist along a lift of the marked coordinates. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}

variable {a b : Rat K} {a' b' : Rat L}

variable {w r g y : Levels → R K} {w' r' g' y' : Levels → R L}
variable {A : Arc π} {φ : K →+* L} {df : R K}

variable {T B : Type*} [CommRing T] [CommRing B] {dx : Point K}


theorem ChartPair.term (t : ChartPair π x x') (p : E) :
    Related π (Term.atPoint x p) (Term.atPoint x' p) := by
  obtain ⟨u,rfl,rfl⟩ := t.base
  exact ⟨Term.atPoint u p,Term.map _ _ _,Term.map _ _ _⟩

theorem ChartPair.contact (t : ChartPair π x x') (i : Fin 22) :
    Related π (Marked.contact x i) (Marked.contact x' i) := t _

theorem ChartPair.opens (t : ChartPair π x x') (h : Marked.Open x) : Marked.Open x' where
  base := (t.term _).ne h.base
  top := (t.term _).ne h.top
  nonzero i := (t.contact i).ne (h.nonzero i)
  unramified i := by
    have b : Related π (2:K) (2:L) := by simpa using Related.nat π 2
    exact (((t.contact i).mul (t.contact i)).sub b).ne (h.unramified i)
  distinct := fun i j l => h.distinct ((t.contact i).unique (l.symm ▸ t.contact j))
  line i := (t.term _).ne (h.line i)
  simple i := (t.term _).ne (h.simple i)
  residual i j l := (t.term _).ne (h.residual i j l)
  chart i := ⟨(t.term _).ne (h.chart i).1,(t.term _).ne (h.chart i).2⟩
  separate i j l := (t.term _).ne (h.separate i j l)
  transverse i := (t.term _).ne (h.transverse i)

theorem pairs_regular (o : Marked.Open x) : pairs x ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => mul_ne_zero (o.nonzero _) (o.nonzero _)

theorem ChartPair.point_rel (t : ChartPair π x x') (i : Ten) (j : Fin 3) :
    Related π (pointOn x i j) (pointOn x' i j) := t.term _

theorem ChartPair.sites (t : ChartPair π (point e) x') : MarkedPair π (site (point e)) (site x') := by
  intro i
  have l := (t.point_rel i 0).inv (chart e i)
  simp only [site,div_eq_mul_inv]
  exact ⟨(t.point_rel i 1).mul l,(t.point_rel i 2).mul l⟩

theorem ChartPair.charts (t : ChartPair π (point e) x') (i) : pointOn x' i 0 ≠ 0 :=
  (t.point_rel i 0).ne (chart e i)

end
end EPI.Incidence.Coble.Deform
