import Research.Result
import Research.Uniform

/-!
# Minimum area under distinct side lengths and uniform random leaf removal

* MO 519868. The minima are defined in Research/PolygonGap.lean.
  Plane.lattice_result gives the limits, strict gap, and ratio bounds.
* MO 519876. Spider.refutation gives a family with reversed collision inequality.
  Spider.false_even_on_spiders refutes the conjecture on this family.
  The path argument counts edges. A spider with m arms of length L has m*L+1 vertices.

Build the project, then run `lake env lean Research.lean` for signatures and axioms.
-/

#check Plane.lattice_result
#check Plane.Strip.upper
#check Plane.improved_ratio
#check Plane.Polygon.single_cycle
#check Plane.Polygon.vertices_injective
#check Plane.attained

#print axioms Plane.lattice_result
#print axioms Plane.Strip.upper
#print axioms Plane.improved_ratio
#print axioms Plane.Polygon.single_cycle
#print axioms Plane.Polygon.vertices_injective
#print axioms Plane.attained
#print axioms Plane.area_limit
#print axioms Plane.liminf_separation
#print axioms Plane.spread
#print axioms Plane.Sieve.certificate
#print axioms Plane.Cloud.polar_count

#check Spider.spider_upper
#check Spider.path_lo
#check Spider.refutation
#check Spider.explicit_counterexample
#check Spider.false_even_on_spiders
#check Spider.near_counterexample
#check Spider.ratio_zero
#check Spider.uniform_step
#check Spider.sufficient_fuel

#print axioms Spider.spider_upper
#print axioms Spider.path_lo
#print axioms Spider.refutation
#print axioms Spider.explicit_counterexample
#print axioms Spider.false_even_on_spiders
#print axioms Spider.near_counterexample
#print axioms Spider.ratio_zero
#print axioms Spider.rooted
#print axioms Spider.all_leaves
#print axioms Spider.leaves_exact
#print axioms Spider.removed
#print axioms Spider.last_path
#print axioms Spider.path_edges
#print axioms Spider.uniform_step
#print axioms Spider.sufficient_fuel
#print axioms Spider.path_phase
#print axioms Spider.point_mass
