module

public import LeanLibrary.ComplexDynamics.Tuning.TreeExtension
public import LeanLibrary.ComplexDynamics.Tuning.AngularDimension
public import LeanLibrary.ComplexDynamics.Tuning.AngularSeparation
public import LeanLibrary.ComplexDynamics.Tuning.AccessFibers
public import LeanLibrary.ComplexDynamics.Tuning.FullGraph
public import LeanLibrary.ComplexDynamics.Tuning.FixedMarks

/-!
# Straightening as a parameter map

Milnor, *Periodic orbits, external rays and the Mandelbrot set*, §8.
See `Root.milnor_8_2` for the parameter theorem in marked-root notation.

* `neutral_multiplier` treats an indifferent fixed point, with no
  arithmetic restriction on its multiplier. `periodic_multiplier` treats
  all nonrepelling periodic orbits in a hybrid chart.
* `parameter_iff` describes the graph on the orbit locus with the root
  sent to the cusp. `parameter_formula` evaluates it across the full
  multiplier disk of the central component.
* `central_tuning` identifies the inverse on the closed main cardioid
  with a homeomorphism onto the closed central component.
  `satellite_tuning` also marks each next attachment.
* `descendant_cycle` gives one point at a deeper level that works for
  every earlier straightening. `tail_parameter` proves injectivity on the
  union of the closed components along any one satellite chain.
* `continuous_off_root` gives continuity in the entire marked return
  locus at every nonroot point. `limit_trace` and `moving_trace` cover
  positive-area filled sets without any density hypothesis.
* `component_image` and `shifted_chain` identify the components and the
  remaining angles. `address_tuning` gives a homeomorphism on the union
  of all closed components of one address, including its initial root.
* `address_image` gives surjectivity on accumulation sets.
  `successive_closed` and `prefix_composition` give composition on
  closed tails, the latter in the inverse direction as a relation.
  `prefix_unique` gives uniqueness over the component union.
  `closed_address_tuning` requires injectivity on the accumulation set.
* `tree_tuning` is a bijection on the full tree of finite satellite
  descendants, including their boundaries, independent of all sector
  and continuation choices. `tree_composition` proves the tuning law
  there.
* For any marked seed, including a primitive one, `Seed.tree_preimage`
  and `Seed.tree_fiber` identify the full preimage of this target tree
  and give global uniqueness over it. `Seed.bounded_tree_tuning` gives
  a homeomorphism when the target periods are bounded.
* Over any closed component `Seed.fiber_product` gives a product with
  a finite fiber, possibly empty. `Seed.primitive_test` reduces unique
  lifting over all such components to primitive centers. For periods
  dividing a given integer, `Seed.center_criterion` separates primitive
  existence from an upper bound on the number of source centers.
* `return_angle_iff` and `angular_count` prove the exact formula
  `marked_center_count` independently of the parameter map.
  `Seed.exact_sum` gives mean multiplicity one at each exact period
  with centers. `Seed.global_component_test` and
  `Seed.injection_criterion` show that either primitive existence or
  primitive injectivity suffices.
* `parabolic_unique` transports characteristic pairs without choosing
  parameter accesses at the target. `component_unique`, `component_lift`
  and `component_tuning` prove unique lifting and a multiplier-preserving
  homeomorphism on the closure of every hyperbolic component.
  `component_union_homeomorphism` gives a simultaneous homeomorphism
  on the union of the individual closures without a period bound.
  `lift_component_limit` gives existence on the closure of this union.
* `DirectDisk.cyclic_order` controls distinct radial limits without
  assuming a boundary extension. It identifies the two angular branches.
  `angular_projection` gives one map on the whole angular Cantor set
  with exactly two preimages for dyadic directions and one otherwise.
  `marked_tuning` realizes that marking simultaneously over hyperbolic
  and noncusp parabolic targets. `AccessMap.prefix_precision` gives the
  dyadic error bound before hitting the fixed direction.
* `tower_impression` realizes each admissible direction by a cluster
  point in the intersection of the marked loci. `no_eventual_period`
  and `tower_dimension` constrain the directions. They do not bound
  the diameter of the intersection.
* `angular_fiber_count` counts solutions of angular congruences.
  `tower_injective` proves that every iterate of doubling is injective
  on the common set. `integer_label_unique` gives an explicit error
  tolerance within one partial return.
* `StraightensTo.first_periodic` computes the first periodic time of
  the critical value. `Seed.first_bound` bounds the corresponding fiber.
* `tendsto_root_of_tendsto_cusp` treats arbitrary approaches to the
  target cusp. In the forward direction `Seed.root_bounded` treats
  bounded target periods and `Seed.cluster_not_hyperbolic` excludes
  hyperbolic cluster values at the root.
* `repelling_comparison` compares complex multipliers of conjugate
  germs. `root_chart_capture` and `root_radial` control the nonvertex
  fixed point. `Seed.root_estimate` bounds the straightened parameter
  for every chart. `Seed.root_continuity` permits growing distortion
  without a period bound. `Seed.root_asymptotic` gives the complex
  leading term under a stronger distortion hypothesis.
  The corresponding `Seed.local_root_estimate`, `Seed.local_root_continuity`
  and `Seed.local_root_asymptotic` only use the quantitative bound near
  repelling nonvertex fixed points of the small return.
* `uniform_repelling_ray` bounds an access period in terms of return
  time and logarithmic multiplier gap. `Individual.period_iff` transfers
  periods in return units without any global landing hypothesis.
* `root_target_log` gives radial convergence of the repelling target
  multiplier. `ray_comparison` controls its argument as well.
  `root_straightening` gives unrestricted continuity at the first root,
  so `continuous_straightening` holds on the entire marked return locus.
* `Root.freeTuning` and `BoundaryCenters.freeCenters` give the free
  monoid on irreducible factors, in root and center coordinates.
  `Root.bit_substitution` derives the word law from the marked map.
  `Root.component_action` proves composition on each closed component
  with arbitrary outer factors. `Root.product_unique` forces the product
  by testing at the cusp. `Root.wake_action` identifies the same
  graph for every choice of representatives of the characteristic rays.
* `BoundaryCenters.frontier_subset` puts every boundary parameter in
  the closure of the centers. `Root.boundary_action` gives simultaneous
  compatible lifts there. `Root.limit_action` proves composition at every
  source approximable by lifts of closed components in the product copy.
* `CriticalRay.rational_parameter_landing` treats every eventually
  periodic angle. `CriticalRay.critical_parameter` takes a rational
  dynamical ray landing at the critical value to the same parameter ray.
* `CriticalRay.postcritical_unique` proves existence and uniqueness over
  all postcritically finite targets. `component_pcf_tuning` gives one
  homeomorphism on their union with the individual component closures.
  `Root.finite_action` proves composition there for postcritically finite
  targets. `Root.finite_limit` permits arbitrary nearby lifts.
* `Root.frontier_lift` gives a boundary lift for every boundary target.
  `Root.boundaryDomain` is one invariant dense Gδ of the boundary on
  which lifts are unique simultaneously for all factors. The tuning
  monoid acts faithfully by topological embeddings. `Root.tendsto_smul`
  allows approximants anywhere in the graph.
* `Root.infinite_targets` proves that deleting all closed hyperbolic
  components and all postcritically finite parameters from that domain
  still leaves a dense Gδ in the boundary.
* `finite_straightening_fiber` proves that every fiber is finite,
  including all exceptional boundary targets and all interior targets.
  `Variation.FiberTests` detects a fixed straightening with a family
  of holomorphic identities. No density of hyperbolicity is assumed.
* `shrinking_iff` transfers diameter convergence in both directions
  for connected sets under a fixed straightening. `address_shrinking`
  and `address_singleton_iff` apply this to deleting a fixed finite
  prefix. `central_image_local` gives a local connectivity criterion
  using the straightened image of the central return continuum.
* `Variation.fixed_window_test` tests all nearby parameters by one
  compact trapping region. `Variation.escape_rigidity` proves rigidity
  for escaping polynomials under conjugacies of bounded displacement.
* `Variation.local_extension` extends the parameter map continuously
  to a plane neighborhood of every nonroot point. Its inverse image
  of M is precisely the marked locus there.
* `return_frontier` identifies the boundary of the copy with its
  intersection with the ambient boundary. `frontier_image` proves
  that the boundary of the copy maps onto the whole boundary of M.
* `Variation.positive_exterior` gives positive local index at escaping
  parameters. `StraightensTo.lifts_near_frontier` gives local surjectivity
  at every nonroot boundary source, even for nearby interior targets.
* `frontierStraightening` gives the canonical homeomorphism of the two
  boundaries. `unique_boundary_lift` requires the source on the boundary.
* `Root.onFrontier` extends the dense Gδ action to a faithful action
  by closed embeddings on the whole boundary. `Root.frontier_composition`
  needs only the source to be on the boundary.
* `return_connected` identifies the full locus with the root component.
  `parameter_surjective` proves that every parameter of M is a target.
* `Root.locus_products` identifies the locus with the filled hull of the
  closure of the roots with that prefix. `Root.diam_products` computes
  its exact diameter from just those roots.
* `Root.product_image`, `whole_level_image` and `whole_limit_image`
  give exact images for full subcopies and satellite intersections.
  `central_shift_iff` and `central_shift_singleton` remove a fixed prefix.
  `local_of_root_test` tests all finite continuations at a common level.
* `Variation.finite_motion` proves exterior holomorphy for finite
  pullbacks by freezing the motion away from the critical locus.
  `holomorphic_straightening` gives holomorphy on the entire interior.
* `Variation.largest_fiber` excludes distinct interior preimages by
  maximizing the distance of an equal-value pair. This yields
  `parameter_bijective` and `straighteningHomeomorph`.
* `Root.project_product` extends the composition law to all interiors.
  `Root.milnor_8_2` packages the closed embeddings of M, their exact
  images and hybrid graphs, the unique composition law and freeness.
  `Root.fullAction` gives the corresponding faithful action on M.
* `orbit_tuning` identifies the image by the closed-sector orbit condition.
  `tower_limit_homeomorphism` identifies the two satellite intersections
  by the specified level map without any shrinking hypothesis.
* `periodic_access_image` and `transport_characteristic` identify individual
  accesses in any hybrid chart by using the parabolic lift as a reference.
  `marked_shift` and `marked_orbits` apply this to all later satellite marks.
  `fixed_marks` distinguishes the two fixed points by deleting them.
* `finite_mark`, `mark_maximum` and `small_mark_log` give the analytic
  multiplier germs, their maximal least log size, and a single analytic
  choice of logarithm below π. They include the last attachment itself.
-/
