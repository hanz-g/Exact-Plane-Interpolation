import EPIPaperISexticOriginalCobleWNamedBidegreeTensorPower

/-! Exact successor recursive equation of the same chosen actual W
named power, only at typed native arrow level. No sections, no chart
frame reductions and no induction in this independent leaf. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q
private abbrev F (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
set_option maxRecDepth 1600 in
theorem original_Coble_W_named_bidegree_tensor_power_succ_arrow
    (n : ℤ) (q k : ℕ) :
    let M : (W K v).Modules := Dn K v p_z n q
    let A : (W K v).Modules := nativeSiteTensorPower (W K v) M (k+1)
    let B : (W K v).Modules := Dn K v p_z (((k+1:ℕ):ℤ)*n) ((k+1)*q)
    let Dk : (W K v).Modules := Dn K v p_z ((k:ℤ)*n) (k*q)
    let eL : A ≅ siteTensor Dk M :=
      TauCeti.SheafOfModules.tensorProductCongrLeft (W K v).sheaf (N := M)
        (originalCobleWNamedBidegreeTensorPowerFrameIso K v p_z n q k)
    ((originalCobleWNamedBidegreeTensorPowerFrameIso K v p_z n q (k+1)).hom : A ⟶ B) =
      ((eL ≪≫ originalCobleWNamedBidegreeTensorIso K v p_z ((k:ℤ)*n) (k*q) n q ≪≫
        originalCobleWNamedBidegreeDegreeTransport K v p_z
          (by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] :
            (k:ℤ)*n+n=(((k+1:ℕ):ℤ)*n))
          ((Nat.succ_mul k q).symm : k*q+q=(k+1)*q)).hom : A ⟶ B) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
