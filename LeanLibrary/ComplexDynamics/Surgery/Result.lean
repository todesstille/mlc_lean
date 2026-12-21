module

public import LeanLibrary.ComplexDynamics.Surgery.RegularFiber
public import LeanLibrary.ComplexDynamics.Surgery.Phases

/-!
# Hybrid straightening and comparison on nested filled sets

See A. Douady and J. H. Hubbard, *On the dynamics of polynomial-like mappings*,
Theorem 1(a). The construction uses the power-map case of the
surgery idea in Proposition 5. The analytic input is the measurable
Riemann mapping theorem in `LeanLibrary.ComplexDynamics.Beltrami`.

* `straightening` gives the precise degree from one regular fiber.
  `straightening_of_not_injOn` constructs such a fiber.
* `PlaneQC` uses one constant for both directions on the whole plane.
* `quadratic_straightening` returns the normalized quadratic polynomial.
  `connected_straightening` includes uniqueness against local charts.
* `milnor_straightening` identifies the parameters in both phases
  for a non-root member of the return locus with given wake data.
* `level_parameter` supplies the common marked parameter at one level.
  `point_composition` and `value_composition_hybrid` compare the
  direct and successive charts on every point of the smaller set.
* `tower` constructs compatible charts at all levels of a satellite
  chain passing the orbit tests. `two_phase_tower` does so in both
  phases with a common sequence of parameters and the old vertices marked.

The tower statements concern dynamical restrictions at given parameters.
Parameter embeddings, their images and shrinking are separate questions.
-/
