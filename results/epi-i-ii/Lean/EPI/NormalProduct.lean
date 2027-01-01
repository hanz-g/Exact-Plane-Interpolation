import EPI.NormalTangent

/-! The actual differentiated decic equations for the product of the sextic with a quartic. The second Leibniz term is absorbed using surjectivity of the quartic jet map. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

variable {i : Fin 9} {j : Ten} {b : Branch} {Q U : H 2 K}

variable {P : K × K} {U W : Fin 2 → K}

variable {u : LocalData K}

variable {g : R K} {w : Motion K}

def Lift (v : Ten → K × K) (a : Div) (f : R K) (w : Motion K) :=
  ∃ r ∈ ambient K a.1.toNat, ∀ i, r + direction (w i) f ∈ markedIdeal (v i) ^ ordersOf a i

theorem lift_iff_fill : Lift v a f w ↔ Fill v a (velocityData f w) := by
  constructor
  · rintro ⟨r,h,k⟩
    refine ⟨-r,(ambient _ _).neg_mem h,fun i => ?_⟩
    change -r - direction (w i) f ∈ _
    rw [show -r - direction (w i) f = -(r + direction (w i) f) by abel]
    exact Submodule.neg_mem _ (k i)
  · rintro ⟨r,h,k⟩
    refine ⟨-r,(ambient _ _).neg_mem h,fun i => ?_⟩
    rw [show -r + direction (w i) f = -(r - direction (w i) f) by abel]
    exact Submodule.neg_mem _ (k i)

theorem lift_iff : Lift v a f w ↔ obstruction v a (velocityData f w) = 0 :=
  lift_iff_fill.trans obstruct_iff.symm

theorem full_fill (h : Torsion.Full v a) (u : LocalData K) : Fill v a u := by
  have k := Torsion.jet_full h
  have e : localJets v a u ∈ LinearMap.range (matrix v a).mulVecLin := k _
  rw [matrix,in_image_iff] at e
  obtain ⟨g,d,q⟩ := e
  exact ⟨g,by rw [mem_restrictTotalDegree];exact d,jets_at_iff.mp q⟩

theorem product_fill (h : f ∈ sections v J) (k : Fill v Cusp.quartic u) :
    Fill v decic (scale f u) := by
  obtain ⟨r,l,a⟩ := k
  obtain ⟨m,b⟩ := mem_sections.mp h
  refine ⟨f*r,?_,fun i => ?_⟩
  · rw [mem_restrictTotalDegree] at l ⊢
    exact (totalDegree_mul _ _).trans (show f.totalDegree+r.totalDegree ≤ 6+4 from Nat.add_le_add m l)
  rw [scale,← mul_sub]
  have e : ordersOf decic i = ordersOf J i + ordersOf Cusp.quartic i := by
    by_cases d : i = 0 <;> simp [ordersOf,decic,Cusp.quartic,J,systemClass,d]
  rw [e,pow_add]
  exact Ideal.mul_mem_mul (b i) (a i)

theorem product_formula (h : f ∈ sections v J) (b : Torsion.Full v Cusp.quartic)
    (g : R K) (w : Motion K) :
    obstruction v decic (velocityData (f*g) w) =
      obstruction v decic (scale g (velocityData f w)) := by
  have t : velocityData (f*g) w = scale f (velocityData g w) + scale g (velocityData f w) :=
    funext fun i => direction_mul (w i) f g
  rw [t,map_add,obstruct_iff.mpr (product_fill h (full_fill b _)),zero_add]

theorem decic_iff [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (h : f ∈ sections (site (point e)) J)
    {g : Quartics (site (point e))} :
    Lift (site (point e)) decic (f*g.val) w ↔ normalForm e (velocityData f w) g = 0 := by
  rw [lift_iff,product_formula h (quartic_full e),pair_zero,obstruct_iff]

end
end EPI.Incidence.Coble.Normal
