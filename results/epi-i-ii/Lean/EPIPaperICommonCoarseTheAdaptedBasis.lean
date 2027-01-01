import EPIPaperICommonCoarseThePivotMatrix

/-! I, §7.5. The prescribed direction, the adapted basis and the lifted shear in every symmetric degree. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
universe u
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {R S V W : Type u} [CommRing R] [CommRing S] {d : ℕ}

section
/-! I, §7.5. Identify the given shear on all symmetric degrees with the action of the elementary matrix. -/
open Overlap

theorem write_act_equiv (p : (Bool → R) ≃ₗ[R] (Bool → R)) (x : Fin (d+1) → R) :
    write (std R) d (act p.toLinearMap d x) = write ((std R).map p) d x := by
  rw [act,write_binary]
  exact LineCover.write_natural p.toLinearMap (P:=std R) (P':=(std R).map p)
    (fun _ => rfl) x

theorem act_slide (t : R) (x : Fin (d+1) → R) :
    act (Coarse.slide t) d x = AffineParameters.shear t d x := by
  let p := pivotEquiv (1:Rˣ) t 0
  have e : Coarse.slide t = p.toLinearMap := by
    change Coarse.slide t = pivot (1:Rˣ) t 0
    simp [pivot,Coarse.slide]
  apply (write (std R) d).injective
  rw [e,write_act_equiv]
  apply write_shear
  · rw [Module.Basis.map_apply]
    change p.toLinearMap (std R false) = std R false
    rw [← e]
    funext i
    cases i <;> simp [Coarse.slide,row_zero,row_one,std]
  rw [Module.Basis.map_apply]
  change p.toLinearMap (std R true) = std R true + t • std R false
  rw [← e]
  funext i
  cases i <;> simp [Coarse.slide,row_zero,row_one,std]
end

section
/-! I, §7.5. The transverse coefficient of the given constant direction is exactly the sum of the first column. -/
variable (a : Rˣ) (c : R)

def adaptedPair : Module.Basis Bool R (Bool → R) :=
  (std R).map (pivotEquiv a 0 c)

theorem adapted_direction :
    (adaptedPair a c).repr (std R true - std R false) true = (a:R) + c := by
  change (std R).repr (unpivot a 0 c (std R true - std R false)) true = _
  simp [std,unpivot,row_one,add_comm]

theorem adapted_write (x : Fin (d+1) → R) :
    write (std R) d (act (pivot a 0 c) d x) = write (adaptedPair a c) d x :=
  write_act_equiv (pivotEquiv a 0 c) x

theorem act_pivot (b : R) (x : Fin (d+1) → R) :
    act (pivot a b c) d x =
      act (pivot a 0 c) d (AffineParameters.shear ((↑a⁻¹:R)*b) d x) := by
  rw [pivot_slide a b c,← act_comp,act_slide]
end

section
/-! I, §7.5. The same invertible change on every smaller open gives compatible changes of all coefficients. -/
variable {p q : Two R}

def actEquiv (l : Function.LeftInverse q p) (r : Function.LeftInverse p q) (d : ℕ) :
    (Fin (d+1) → R) ≃ₗ[R] (Fin (d+1) → R) where
  toLinearMap := act p d
  invFun := act q d
  left_inv := act_left p q l d
  right_inv := act_left q p r d

theorem extend_id (p : Two R) : extendPair (RingHom.id R) p = p := by
  apply (std R).ext
  intro i
  rw [extendPair_std]
  rfl

theorem extend_pivot (g : R →+* S) (a : Rˣ) (b c : R) :
    extendPair g (pivot a b c) =
      pivot (Units.map (g : R →* S) a) (g b) (g c) := by
  rw [pivot,extend_matrix,pivot,map_mul,map_add,map_one,map_mul,← map_inv]
  rfl

theorem act_map_pivot (g : R →+* S) (a : Rˣ) (b c : R) (x : Fin (d+1) → R) :
    act (pivot (Units.map (g : R →* S) a) (g b) (g c)) d (g ∘ x) =
      g ∘ act (pivot a b c) d x := by
  rw [← extend_pivot,act_over]
end

section
/-! I, §7.5. The third order direction is expressed using the adapted basis itself. The sole shear agrees in every degree. -/
open Polynomial
variable {K : Type u} [Field K] {z : Fin 3 → K} {u v : Fin 3 → ℤ} {N l : ℕ}
variable (c : Away z R) (h : IsUnit (c.φ X))
variable (p : PivotPolys z u v N l)

namespace PivotPolys

def markedMatrix := pivot (c.prod u) 0 (p.lower c)

theorem marked_map (g : R →+* S) :
    extendPair g (p.markedMatrix c) = p.markedMatrix (c.map g) := by
  rw [markedMatrix,extend_pivot,c.map_prod,map_zero,p.map_lower]
  rfl

theorem offDiagonal_map (g : R →+* S) :
    g (p.offDiagonal c h) = p.offDiagonal (c.map g) (h.map g) := by
  rw [offDiagonal,map_mul,c.inv_prod,p.map_upper]
  rfl

theorem paste (x : Fin (d+1) → R) :
    act (p.markedMatrix c) d (AffineParameters.shear (p.offDiagonal c h) d x) =
      act (p.matrix c h) d x := (act_pivot _ _ _ _).symm

theorem third_ideal (I : Ideal R) (t : c.φ X ∈ I) :
    (adaptedPair (c.prod u) (p.lower c)).repr (std R true - std R false) true ∈ I^3 := by
  rw [adapted_direction]
  exact (I^3).mem_of_dvd (p.direction c) (Ideal.pow_mem_pow t _)
end PivotPolys
end

end
end EPI.FastChain.Coarse
