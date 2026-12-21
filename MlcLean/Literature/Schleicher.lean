module

public import LeanLibrary.ComplexDynamics.Schleicher.Result

/-!
# Parameter fibers and shrinking copies

The exports distinguish periodic separation from full rational separation.
The last theorem concerns a nested sequence of full tuned copies with
diameters tending to zero. General transport of all rational fibers
under arbitrary tunings is outside the scope of these statements.
-/

public section
namespace MlcLean.Literature.Schleicher

export LeanLibrary.Schleicher (local_at_trivial_fiber periodic_singleton_iff
  shrinking_iff_fiber local_of_shrinking)

end MlcLean.Literature.Schleicher
