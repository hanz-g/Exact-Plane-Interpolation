import EPI.NormalDual

/-! Plane form of the normal duality in Part I, Lemma 2.4. Multiplication induces the full dual of the space of quartics. Variations fixing the value at each mark already fill it. -/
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

open EPIShared.ActualAtSitesMatrix
variable {u : LocalData K}

variable [CharZero K] [IsAlgClosed K]

abbrev Quartics (v : Ten → K × K) := sections v Cusp.quartic

def functional (e : FieldOfDefinition →+* K) : LocalData K →ₗ[K] K :=
  (scalar e).toLinearMap.comp (obstruction (site (point e)) decic)

theorem functional_zero (e : FieldOfDefinition →+* K) :
    functional e u = 0 ↔ Fill (site (point e)) decic u := by
  rw [← obstruct_iff]
  exact map_eq_zero_iff _ (scalar e).injective

def normalForm (e : FieldOfDefinition →+* K) :
    LocalData K →ₗ[K] Dual K (Quartics (site (point e))) where
  toFun u := {
    toFun := fun f => functional e (scale f.val u)
    map_add' := fun f g => by
      rw [← map_add];apply congrArg;funext i;exact add_mul f.val g.val (u i)
    map_smul' := fun c f => by
      rw [RingHom.id_apply,← map_smul];apply congrArg;funext i;exact smul_mul_assoc c f.val (u i)
  }
  map_add' u v := by
    ext f
    change functional e (scale f.val (u+v)) = functional e (scale f.val u) +
      functional e (scale f.val v)
    rw [← map_add];apply congrArg;funext i;exact mul_add f.val (u i) (v i)
  map_smul' c u := by
    ext f
    change functional e (scale f.val (c • u)) = c • functional e (scale f.val u)
    rw [← map_smul];apply congrArg;funext i;exact mul_smul_comm c f.val (u i)

theorem pair_zero {f : Quartics (site (point e))} :
    normalForm e u f = 0 ↔ Fill (site (point e)) decic (scale f.val u) :=
  functional_zero e

theorem moving_onto (e : FieldOfDefinition →+* K) :
    Function.Surjective ((normalForm e).domRestrict (moving (site (point e)))) := by
  apply onto_dual
  intro f z
  apply Subtype.ext
  by_contra b
  obtain ⟨u,k,l⟩ := detect e f.property b
  exact l ((pair_zero (e:=e) (u:=u) (f:=f)).mp (z ⟨u,k⟩))

theorem full_pairing (e : FieldOfDefinition →+* K) :
    ∃ D : Coker (site (point e)) J ≃ₗ[K] Dual K (Quartics (site (point e))),
      ∀ u, D (obstruction (site (point e)) J u) = normalForm e u := by
  apply perfect
  · intro u h
    ext f
    exact pair_zero.mpr (multiply_fill (obstruct_iff.mp h) f.property)
  · intro t
    obtain ⟨u,l⟩ := moving_onto e t
    exact ⟨u.val,l⟩
  change finrank K _ = finrank K (Quartics (site (point e)) →ₗ[K] K)
  rw [j_dim,finrank_linearMap,finrank_self,mul_one]
  exact (quartic_three e).symm

theorem normal_onto (e : FieldOfDefinition →+* K) :
    Function.Surjective ((obstruction (site (point e)) J).domRestrict (moving (site (point e)))) := by
  obtain ⟨D,h⟩ := full_pairing e
  intro b
  obtain ⟨u,l⟩ := moving_onto e (D b)
  exact ⟨u,D.injective ((h u.val).trans l)⟩

end
end EPI.Incidence.Coble.Normal
