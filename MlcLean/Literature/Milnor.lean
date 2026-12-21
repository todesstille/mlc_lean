module

public import LeanLibrary.ComplexDynamics.Satellite.Milnor
public import LeanLibrary.ComplexDynamics.MilnorUniformization.Result
public import LeanLibrary.ComplexDynamics.RationalSatelliteChains.Result
public import LeanLibrary.ComplexDynamics.FourRayReturn.Result
public import LeanLibrary.ComplexDynamics.MilnorGeometry.Result
public import LeanLibrary.ComplexDynamics.SatelliteSimplicity.Result
public import LeanLibrary.ComplexDynamics.Tuning.FullTuning

/-!
# Components, four rays and tuning

Selected results related to Milnor, *Periodic Orbits, External Rays and the
Mandelbrot Set*. The statement of §8.1 below uses a characteristic gap.
The parameter theorem in §8.2 uses a marked root, with the cusp as the unit.
-/

public section
namespace MlcLean.Literature.Milnor

export LeanLibrary.Satellite (milnor_seven)
export LeanLibrary.MilnorUniformization (uniformization_closed)
export LeanLibrary.RationalSatelliteChains (chain_from_main)
export LeanLibrary.FourRayReturn (milnor_8_1)
export LeanLibrary.MilnorGeometry (milnor_geometry milnor_connected_return portrait_locus_eq)
export LeanLibrary.SatelliteSimplicity (simple_at_level tower_simply_renormalizable)
export LeanLibrary.Tuning.Root (milnor_8_2)

end MlcLean.Literature.Milnor
