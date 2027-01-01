import EPIPaperIJetRepresentativeEquivalence

/-! Kernel dimension depends only on the two obstruction classes.
The equivalences fix the residue polynomial and the top coefficients. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp

namespace CentralJets
open MarkedCharts
variable (X : Actual v A f) (D : Div) (l : Ten) (i : Fin 2) (z : TestRow A → K)

open LinearMap

def classOfRow (v : Ten → K × K) (A : Div) :=
  (LinearMap.range (Normal.matrix v A).mulVecLin).mkQ

theorem same_class {z z' : TestRow A → K}
    (t : classOfRow v A z = classOfRow v A z') :
    ∃ h, z' = z + jetRows A v h := by
  have m : z' - z ∈ range (Normal.matrix v A).mulVecLin := by
    rw [← Submodule.ker_mkQ (range (Normal.matrix v A).mulVecLin),mem_ker,map_sub,sub_eq_zero]
    exact t.symm
  obtain ⟨h,e⟩ := m
  have u : (Normal.matrix v A).mulVecLin = jetRows A v := by
    rw [← jet_field,LinearMap.mulVecLin_toMatrix']
  rw [u] at e
  exact ⟨h,by rw [e,add_sub_cancel]⟩

def count (v : Ten → K × K) (T : Div) (f s : R K) (a c : ℕ)
    (U : Submodule K (Fin (a+1) → Coord f)) (V : Submodule K (Fin (c+1) → Coord s)) :=
  finrank K (ker (difference (weightedTrace v T f s a c)
    (((tailMap f a).domRestrict U).prodMap ((tailMap s c).domRestrict V))))

theorem nullity_eq {L R T : Type u} [AddCommGroup L] [Module K L]
    [AddCommGroup R] [Module K R] [AddCommGroup T] [Module K T]
    (f : L →ₗ[K] T) (g : R →ₗ[K] T) (e : L ≃ₗ[K] R) (h : ∀ z, g (e z) = f z) :
    finrank K (ker f) = finrank K (ker g) := by
  have aux : ∀ z, z ∈ ker f ↔ e z ∈ ker g := by
    intro z
    rw [mem_ker,mem_ker,h]
  let w : ker f ≃ₗ[K] ker g :=
    { toFun := fun z => ⟨e z.val,(aux _).mp z.property⟩
      invFun := fun z => ⟨e.symm z.val,(aux _).mpr (by rw [e.apply_symm_apply]; exact z.property)⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (e.apply_symm_apply z.val)
      map_add' := fun u v => Subtype.ext (map_add e u.val v.val)
      map_smul' := fun k v => Subtype.ext (map_smul e k v.val) }
  exact w.finrank_eq

variable {B T : Div} {z z' : TestRow A → K} {w w' : TestRow B → K}
def nullity (X : Actual v A f) (Y : Actual v B s) (D T : Div)
    (z : TestRow A → K) (w : TestRow B → K) (q p a c : ℕ) :=
  count v T f s a c (space X D s z q p a c a) (space Y D f w p q c a c)

theorem count_eq (v : Ten → K × K) (T : Div)
    {U U' : Submodule K (Fin (a+1) → Coord f)}
    {V V' : Submodule K (Fin (c+1) → Coord s)}
    (P : U ≃ₗ[K] U') (Q : V ≃ₗ[K] V')
    (hp : ∀ u, (P u).val (Fin.last a) = u.val (Fin.last a))
    (hq : ∀ w, (Q w).val (Fin.last c) = w.val (Fin.last c)) :
    count v T f s a c U V = count v T f s a c U' V' := by
  unfold count
  refine nullity_eq _ _ ((LinearEquiv.refl K (sections v T)).prodCongr (P.prodCongr Q)) ?_
  intro x
  exact congrArg (fun b => weightedTrace v T f s a c x.1 - b)
    (Prod.ext (hp x.2.1) (hq x.2.2))

theorem invariance (X : Actual v A f) (Y : Actual v B s) (D T : Div)
    (q p a c : ℕ) (e : classOfRow v A z = classOfRow v A z')
    (d : classOfRow v B w = classOfRow v B w') :
    nullity X Y D T z w q p a c = nullity X Y D T z' w' q p a c := by
  obtain ⟨j,rfl⟩ := same_class e
  obtain ⟨k,rfl⟩ := same_class d
  let P := reindex X D s z q p a c a j
  let Q := reindex Y D f w p q c a c k
  exact count_eq v T P Q (fun u => reindex_last X D j u) (fun u => reindex_last Y D k u)

end CentralJets

end
end EPI.Incidence.Coble.TwoWeights
