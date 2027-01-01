import EPI.FastSmoothLocal

/-! Global reduction to integral points above the ten exceptional lines. No compactness or stable reduction theorem is required. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}
variable {k₁₀ : Ten}

theorem unscale {p : L × L} (r : c ≠ 0)
    (a : c • P' = (c • P') 0 • planePoint p) : P' = P' 0 • planePoint p := by
  have u := congrArg (fun x : Fin 3 → L => c⁻¹ • x) a
  change c⁻¹ • (c • P') = c⁻¹ • ((c * P' 0) • planePoint p) at u
  rwa [smul_smul,smul_smul,← mul_assoc,inv_mul_cancel₀ r,one_mul,one_smul] at u

theorem affine_at_point (p : L × L) (z : P' 0 ≠ 0) (v : P' = P' 0 • planePoint p)
    (h : Singular P' (ValuedArc.form d q')) (t : q'.totalDegree ≤ d) :
    Singular (markCoordinate p) q' := by
  have a := h.scale (form_degree ..) (P' 0)⁻¹
  have u : (P' 0)⁻¹ • P' = planePoint p := by
    conv_lhs => rhs;rw [v]
    rw [smul_smul,inv_mul_cancel₀ z,one_smul]
  rw [u] at a
  have m := a.affine_at
  rwa [affine_form t] at m

theorem Deformation.reduction [CharZero K] [IsAlgClosed K] (b : Actual t₁.marks fast t₁.fastCurve)
    (p : MarkedPair π (site (point t₁.e)) t₁.marks)
    (d : ∀ i, Near π (t₁.marks i) (ordersOf fast i) t₁.fastCurve) :
    SmoothMarked t₁.marks fast t₁.fastCurve := by
  refine ⟨b,fun R n h => ?_,fun i j _ y => (d i).exceptional t₁.valuation (b.order i).1 j y⟩
  obtain ⟨c,v,r,w,a⟩ := t₁.valuation R n
  obtain ⟨u,s⟩ := t₁.mark_limit (P':=c • R) a w (h.scale (form_degree ..) c)
  obtain ⟨i,rfl⟩ := reordered.2 u
  obtain ⟨x,k⟩ := s.scale (mark_ne (opens t₁.e) (point_solves t₁.e) _)
  change v = x • Image.mark (point t₁.e) (ordered i) at k
  rw [Coble.homogeneous t₁.e i,smul_smul] at k
  obtain ⟨z,j,u,y⟩ := affine_chart (P':=c • R) a w _ k
  have g : R 0 ≠ 0 := right_ne_zero_of_mul u
  have l := unscale r y
  have t := affine_at_point z g l h (by rw [← b.degree];omega)
  have q := (d i).only t₁.valuation (b.order i).1 j (mark_coord p i) t
  have e : z = t₁.marks i := Prod.ext (congrFun q 0) (congrFun q 1)
  exact ⟨i,g,e ▸ l⟩

end
end EPI.Incidence.Coble.FastSmooth
