import BiranIIProjStructureRead

/-! A light generic layer: no Rees algebra or smooth center imports. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
variable {C : Type u} {σ : Type*} [CommRing C] [SetLike σ C] [AddSubgroupClass σ C]
    (G : ℕ → σ) [GradedRing G]

def projGlobalRing : CommRingCat.{u} := Γ(Proj G, ⊤)

variable {A : Type*} [CommRing A]

def projGammaCoeff (e : A →+* G 0) : A →+* projGlobalRing G :=
  (projStructureDegreeZero G).comp e

@[instance_reducible]
def projGammaAlgebra (e : A →+* G 0) : Algebra A (projGlobalRing G) :=
  (projGammaCoeff G e).toAlgebra

set_option maxHeartbeats 18000 in
theorem projGamma_read_coeff (e : A →+* G 0) (a : A) {f : C} {m : ℕ} (hf : f ∈ G m) (hm : 0 < m) :
    projChartStructureRead G f hf hm (projGammaCoeff G e a) =
      algebraMap (G 0) (HomogeneousLocalization.Away G f) (e a) :=
  RingHom.congr_fun (projChartStructureRead_degreeZero G f hf hm) (e a)

end
end BiranII
