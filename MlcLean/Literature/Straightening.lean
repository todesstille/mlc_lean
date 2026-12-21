module

public import LeanLibrary.ComplexDynamics.Surgery.Quadratic
public import LeanLibrary.ComplexDynamics.Surgery.Phases
public import LeanLibrary.ComplexDynamics.Tuning.TowerHomeomorphism
public import LeanLibrary.ComplexDynamics.Tuning.WholeShift

/-!
# Quadratic straightening and the full tuned copy

Quadratic-like restrictions, the two phase normalizations and composition on
parameter loci. The domain and connectedness assumptions are in each statement.
-/

public section
namespace MlcLean.Literature.Straightening

export LeanLibrary.Surgery (quadratic_straightening connected_straightening milnor_straightening)
export LeanLibrary.Tuning (tower_locus tower_product orbit_tuning tower_limit_homeomorphism)
export LeanLibrary.Tuning.Root (product_copy)

end MlcLean.Literature.Straightening
