module

public import LeanLibrary.ComplexDynamics.Schleicher.RationalZone

/-!
# Rational and periodic parameter fibers for z ↦ z²+c

* `Line`, `Separates` and `fiber` use the two kinds of rational separation
  lines in Schleicher, math/9902155, Definitions 3.1–3.2.
  `local_at_trivial_fiber` gives a basis of connected neighborhoods.
  `trivial_fiber_landing` controls whole impressions, and `global_of_trivial`
  gives the global implication using just the boundary fibers.
* `periodicFiber` tests only periodic pairs. It is a compact continuum
  and includes the full rational fiber. `periodic_tuning` proves exact
  transfer of the cuts between two points in the same full copy, as in
  the proof of Corollary 3.2 of Schleicher, math/9902156.
* `crossing_contact` detects a point of contact by the first critical
  return test that fails anywhere on a continuum. `outside_obstruction`,
  `fiber_transport` and `trivial_periodic_iff` control points outside the
  copy. `deep_periodic_iff` applies to arbitrarily deep returns.
* `dyadic_neighbors` identifies the two periodic grid neighbors of a
  nonzero dyadic as a characteristic pair for all sufficiently high grids.
  `copy_contact_free` rules out contacts in the periodic fiber at every
  nonroot member of a marked copy. `satellite_fibers` discharges the
  condition in `tower_fiber_criterion` without any diameter assumption.
* `high_copies_inside` and `deep_comparable` compare the full loci through
  the same parameter. `deep_fibers` identifies both fibers with the
  intersection of all these copies for arbitrarily high marked returns.
  `tuning_deep_fiber` gives the exact image of this fiber under any tuning.
* `copies_limit` gives the Hausdorff and diameter limits of any family of
  copies through a common parameter with periods tending to infinity.
  `local_of_shrinking` proves both singleton statements and connected
  neighborhoods for the intersection of nested shrinking full copies.
* `boundary_pair` covers the boundary of each deep fiber by at most
  two intersecting full parameter impressions. `impression_diameter`
  bounds its diameter between the maximum and sum of their diameters.
* `tower_incident` identifies the directions with the intersection of
  the angular Cantor sets. `single_impression` and `two_directions`
  give the exact alternatives according to whether denominators exceed
  two infinitely often or the chain eventually doubles at every step.
* `dyadic_trivial` gives both singleton fibers and unrestricted landing
  for every nonzero dyadic direction. `dyadic_small_wake` places a
  whole closed limb in any neighborhood of the tip.
* `punctures_connected` and `copy_punctures` allow simultaneous removal
  of any subset of the attachment values in the original and tuned sets.
  `tuned_dyadic_time` gives the exact preperiod of the critical value.
* `decoration_component` identifies the unique attachment of each
  complementary component in M and proves point separation.
  `transport_off_tips` gives exact periodic fiber transport outside
  the closed main cardioid and the dyadic tips. The periodic fiber
  of the cusp is the whole closed main cardioid.
* `decoration_theorem` proves Theorem 3.1 of math/9902156 for every
  full quadratic copy. `attachment_wall` fixes a rational pair at each
  contact of a proper copy simultaneously for all its incident pieces.
  `realized_tips` and `tip_iff_cut` characterize exactly those contacts.
  `infinite_tips` and `nonroot_cycle` give infinitude and repulsion.
* `fiber_in_copy` localizes full fibers off the attachment set.
  `continuum_copies` and `continuum_deep_fiber` give connected sections
  of arbitrary subcontinua of M whenever these sections are nonempty.
* `CriticalAccess.same_clock` transfers all critical orbit relations
  within a periodic fiber between parameters with rational dynamical
  access to the critical value. `periodic_rigidity` uses nested wakes
  and a limiting continuum of return orbits to prove triviality.
* `nonroot_rigidity` gives singleton periodic and full fibers, connected
  neighborhoods and unrestricted landing at all nonroot attachments.
  `noncusp_transport` gives exact periodic transport except at the source
  cusp. `periodic_singleton_iff` has no exception.
* `tuning_zone_iff` makes the union of the nontrivial periodic fibers
  of rational landing points invariant under every tuning. Outside it
  `off_zone_transport` and `off_zone_trivial_iff` prove exact full
  fiber transport and the equivalence in Corollary 3.2.

The all-parameter theorem for rational fibers remains open in this
library. Pointwise connected neighborhoods are not asserted open.
-/
