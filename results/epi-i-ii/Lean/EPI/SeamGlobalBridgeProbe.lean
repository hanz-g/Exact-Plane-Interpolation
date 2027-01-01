import EPI.SeamGlobalBridgeCoordinate

/-! Every algebra-valued point of the polynomial quotient reads the chart variable by evaluation. -/
namespace EPI.Incidence.Coble.GlobalBridge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.SplitSections EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.LocalDisk
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {R : Type u} [CommRing R] [Algebra K R] (P : Polynomial R)

def baseAlg : R →ₐ[K] polynomialRingAt P :=
  (Ideal.Quotient.mkₐ K (Ideal.span {P})).comp Polynomial.CAlgHom

def localX : polynomialRingAt P := Ideal.Quotient.mk _ (X : Polynomial R)

theorem constant (a : R) : baseAlg (K:=K) P a = Ideal.Quotient.mk _ (C a) := rfl

theorem composed (φ : polynomialRingAt P →ₐ[K] A) :
    φ.toRingHom.comp (probe P) = (Polynomial.aeval (φ (localX P)) : Polynomial K →ₐ[K] A).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    change φ (Ideal.Quotient.mk _ (Polynomial.map (algebraMap K R) (C a))) =
      Polynomial.aeval (φ (localX P)) (C a)
    rw [Polynomial.map_C,aeval_C,← constant (K:=K)]
    exact (φ.comp (baseAlg P)).commutes _
  · change φ (Ideal.Quotient.mk _ (Polynomial.map (algebraMap K R) X)) =
      Polynomial.aeval (φ (localX P)) X
    rw [Polynomial.map_X,aeval_X]
    rfl

end
end EPI.Incidence.Coble.GlobalBridge
