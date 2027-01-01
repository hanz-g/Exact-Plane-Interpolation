import EPIPartI
import EPIPair
import EPIIdeal
import EPIPaperIITransportDiffeomorphism
import EPISeam
import EPI.I_II.Expand

/-!
# Exact Plane Interpolation I–II

This module adds one entry point, EPI.I_II.simultaneous_explicit. Its six
conjuncts are checked together at universe zero. In order these are

* I.A and I.B for every simultaneous-minimum configuration
* nonemptiness of that locus
* I.2.1 and the two-contact estimates from I.3 on one marked surface
* II.A in terms of sections with prescribed vanishing and critical jets
* II.B including both compact thresholds and inverse formulas
* II.3.1 with the two maxima, the minimum and the ordered open bounds

The named lemmas below give the readable statements before expansion.
The kernel checks their proofs directly at the expanded types.
-/
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

run_cmd Lean.Elab.Command.liftCoreM <|
  EPI.I_II.Expand.install `EPI.I_II.simultaneous_explicit #[
    `EPI.Incidence.Coble.AlgebraicGerm.EqualRay.partI_minimum,
    `EPI.Incidence.Coble.AlgebraicGerm.EqualRay.partI_exists,
    `EPI.I_II.Explicit.Smoothing.partI_pair,
    `EPI.I_II.Explicit.partII_gluing,
    `BiranII.Transport.theoremB093,
    `EPI.I_II.Explicit.partII_simultaneous]
