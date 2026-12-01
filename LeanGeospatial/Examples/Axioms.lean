import LeanGeospatial
import LeanGeospatial.Examples.Administrative
import LeanGeospatial.Examples.Intersects
import LeanGeospatial.Examples.Measurement
import LeanGeospatial.Examples.Touches
import LeanGeospatial.RegularClosed
import LeanGeospatial.NineIntersection
import LeanGeospatial.Examples.NineIntersection
import LeanGeospatial.RCC8
import LeanGeospatial.Examples.RCC8
import LeanGeospatial.Examples.Homeomorph
import LeanGeospatial.Examples.GenericSpace
import LeanGeospatial.Examples.Manifold
import LeanGeospatial.Examples.Products
import LeanGeospatial.Examples.ConnectedComplete
import LeanGeospatial.Examples.Circle
import LeanGeospatial.Examples.Dimension3
import LeanGeospatial.Composition
import LeanGeospatial.CompositionTable.Cells
import LeanGeospatial.Examples.PublishedTable
import LeanGeospatial.Examples.Validator
import LeanGeospatial.Examples.PathConsistency
import LeanGeospatial.GeoSPARQL.Counterexamples
import LeanGeospatial.Examples.DimensionalCells
import LeanGeospatial.GeoSPARQL.Table2.Counterexamples
import LeanGeospatial.SFA.Compare
import LeanGeospatial.Examples.Prover
import LeanGeospatial.Examples.ComputationalPolygon
import LeanGeospatial.Examples.SFGeometries
import LeanGeospatial.Examples.ThreeSpaces
import LeanGeospatial.Spaces.RationalStereographic

/-!
# Axiom audit

Each theorem below may depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). Results about the plane use all
three; they come in through Mathlib's construction of the real numbers. Some
results stated for sets in any type need fewer: `within_trans` needs none,
and `intersects_symm` does without `Classical.choice`. If anything in this
project adds an `axiom` or leaves a proof unfinished (which shows up as
`sorryAx`), the expected messages stop matching and `lake build` fails.
-/

/-- info: 'Geospatial.within_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.within_refl

/-- info: 'Geospatial.within_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.within_trans

/-- info: 'Geospatial.contains_iff_within' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.contains_iff_within

/-- info: 'Geospatial.intersects_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.intersects_symm

/-- info: 'Geospatial.disjoint_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.disjoint_symm

/-- info: 'Geospatial.Disjoint.not_intersects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Disjoint.not_intersects

/-- info: 'Geospatial.intersects_not_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.intersects_not_transitive

/-- info: 'Geospatial.Examples.Administrative.districtA_within_provinceC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Administrative.districtA_within_provinceC

/-- info: 'Geospatial.Examples.Intersects.intersects_chain_does_not_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Intersects.intersects_chain_does_not_close

/-- info: 'Geospatial.Examples.Measurement.distance_p1_p2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Measurement.distance_p1_p2

/-- info: 'Geospatial.Examples.Measurement.area_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Measurement.area_square

/-- info: 'Geospatial.touches_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.touches_symm

/-- info: 'Geospatial.Touches.inter_subset_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Touches.inter_subset_boundary

/-- info: 'Geospatial.Rect.interior_toRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Rect.interior_toRegion

/-- info: 'Geospatial.Rect.boundary_toRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Rect.boundary_toRegion

/-- info: 'Geospatial.Examples.Touches.touches_distinguishes_from_intersects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Touches.touches_distinguishes_from_intersects

/-- info: 'Geospatial.Examples.Touches.intersects_not_imp_touches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Touches.intersects_not_imp_touches

/-- info: 'Geospatial.RegularClosedRegion.inter_subset_boundary_of_touches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RegularClosedRegion.inter_subset_boundary_of_touches

/-- info: 'Geospatial.RegularClosedRegion.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RegularClosedRegion.union

/-- info: 'Geospatial.Touches.not_exists_regularClosed_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Touches.not_exists_regularClosed_inter

/-- info: 'Geospatial.Rect.closure_interior_toRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Rect.closure_interior_toRegion

/-- info: 'Geospatial.Rect.segment_not_regularClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Rect.segment_not_regularClosed

/-- info: 'Geospatial.Examples.Touches.A_inter_B_subset_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Touches.A_inter_B_subset_boundaries

/-- info: 'Geospatial.Examples.Touches.shared_edge_not_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Touches.shared_edge_not_area

/-- info: 'Geospatial.interior_union_boundary_union_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.interior_union_boundary_union_exterior

/-- info: 'Geospatial.existsUnique_stratum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.existsUnique_stratum

/-- info: 'Geospatial.iUnion_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.iUnion_cell

/-- info: 'Geospatial.cell_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.cell_disjoint

/-- info: 'Geospatial.RegularClosedRegion.disjoint_iff_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RegularClosedRegion.disjoint_iff_cells

/-- info: 'Geospatial.RegularClosedRegion.touches_iff_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RegularClosedRegion.touches_iff_cells

/-- info: 'Geospatial.RegularClosedRegion.within_iff_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RegularClosedRegion.within_iff_cells

/-- info: 'Geospatial.RegularClosedRegion.contains_iff_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RegularClosedRegion.contains_iff_cells

/-- info: 'Geospatial.Examples.NineIntersection.empty_within_but_II_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.NineIntersection.empty_within_but_II_empty

/-- info: 'Geospatial.Examples.NineIntersection.segment_within_but_II_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.NineIntersection.segment_within_but_II_empty

/-- info: 'Geospatial.RCC8.existsUnique_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.existsUnique_relation

/-- info: 'Geospatial.RCC8.pairwise_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.pairwise_disjoint

/-- info: 'Geospatial.RCC8.jointly_exhaustive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.jointly_exhaustive

/-- info: 'Geospatial.RCC8.Relation.holds_converse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Relation.holds_converse

/-- info: 'Geospatial.RCC8.po_iff_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.po_iff_cells

/-- info: 'Geospatial.RCC8.not_within_iff_IE_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.not_within_iff_IE_nonempty

/-- info: 'Geospatial.Examples.RCC8.T_A_only_tpp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.RCC8.T_A_only_tpp

/-- info: 'Geospatial.Examples.RCC8.N_A_ntpp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.RCC8.N_A_ntpp

/-- info: 'Geospatial.Examples.RCC8.A_C_only_po' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.RCC8.A_C_only_po

/-- info: 'Geospatial.RCC8.mem_compose_converse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.mem_compose_converse

/-- info: 'Geospatial.RCC8.compose_converse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.compose_converse

/-- info: 'Geospatial.RCC8.Relation.realizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Relation.realizable

/-- info: 'Geospatial.RCC8.eq_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.eq_compose

/-- info: 'Geospatial.RCC8.compose_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.compose_eq

/-- info: 'Geospatial.RCC8.ntpp_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.ntpp_trans

/-- info: 'Geospatial.RCC8.ntpp_compose_ntpp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.ntpp_compose_ntpp

/-- info: 'Geospatial.RCC8.ntppi_compose_ntppi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.ntppi_compose_ntppi

/-- info: 'Geospatial.RCC8.schema_sigOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.schema_sigOf

/-- info: 'Geospatial.RCC8.sigOf_mem_sigs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.sigOf_mem_sigs

/-- info: 'Geospatial.RCC8.mem_table_of_mem_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.mem_table_of_mem_compose

/-- info: 'Geospatial.RCC8.realizes_of_mem_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.realizes_of_mem_table

/-- info: 'Geospatial.RCC8.compose_eq_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.compose_eq_table

/-- info: 'Geospatial.RCC8.compose_dc_dc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.compose_dc_dc

/-- info: 'Geospatial.RCC8.compose_ec_ec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.compose_ec_ec

/-- info: 'Geospatial.RCC8.compose_ec_ntpp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.compose_ec_ntpp

/-- info: 'Geospatial.RCC8.compose_tppi_tpp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.compose_tppi_tpp

/-- info: 'Geospatial.RCC8.compose_ntpp_ntppi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.compose_ntpp_ntppi

/-- info: 'Geospatial.Examples.PublishedTable.table_eq_published' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.PublishedTable.table_eq_published

/-- info: 'Geospatial.RCC8.Graph.check_contradictory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Graph.check_contradictory

/-- info: 'Geospatial.RCC8.Graph.check_entailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Graph.check_entailed

/-- info: 'Geospatial.RCC8.Graph.check_possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Graph.check_possible

/-- info: 'Geospatial.RCC8.Graph.checkList_toVerdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Graph.checkList_toVerdict

/-- info: 'Geospatial.RCC8.triangle_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.triangle_realizes

/-- info: 'Geospatial.Examples.Validator.nested_entails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Validator.nested_entails

/-- info: 'Geospatial.Examples.Validator.touching_possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Validator.touching_possible

/-- info: 'Geospatial.Examples.Validator.touching_each_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Validator.touching_each_occurs

/-- info: 'Geospatial.Examples.Validator.inconsistent_has_no_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Validator.inconsistent_has_no_model

/-- info: 'Geospatial.GeoSPARQL.holds_of_rcc8Pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.holds_of_rcc8Pattern

/-- info: 'Geospatial.GeoSPARQL.rcc8Pattern_of_dc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.rcc8Pattern_of_dc

/-- info: 'Geospatial.GeoSPARQL.rcc8Pattern_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.rcc8Pattern_of_eq

/-- info: 'Geospatial.GeoSPARQL.rcc8Pattern_of_ntpp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.rcc8Pattern_of_ntpp

/-- info: 'Geospatial.GeoSPARQL.rcc8Pattern_of_ntppi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.rcc8Pattern_of_ntppi

/-- info: 'Geospatial.GeoSPARQL.table5_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.table5_row

/-- info: 'Geospatial.GeoSPARQL.table5_within_row_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.table5_within_row_fails

/-- info: 'Geospatial.GeoSPARQL.table5_contains_row_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.table5_contains_row_fails

/-- info: 'Geospatial.GeoSPARQL.sf_intersects_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.sf_intersects_pattern

/-- info: 'Geospatial.GeoSPARQL.sf_intersects_table6_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.sf_intersects_table6_pattern

/-- info: 'Geospatial.GeoSPARQL.sf_within_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.sf_within_pattern

/-- info: 'Geospatial.GeoSPARQL.sf_overlaps_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.sf_overlaps_pattern

/-- info: 'Geospatial.GeoSPARQL.Counterexamples.ec_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Counterexamples.ec_counterexample

/-- info: 'Geospatial.GeoSPARQL.Counterexamples.po_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Counterexamples.po_counterexample

/-- info: 'Geospatial.GeoSPARQL.Counterexamples.tpp_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Counterexamples.tpp_counterexample

/-- info: 'Geospatial.GeoSPARQL.Counterexamples.eq_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Counterexamples.eq_counterexample

/-- info: 'Geospatial.Geometry.existsUnique_stratum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Geometry.existsUnique_stratum

/-- info: 'Geospatial.point_boundary_ne_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.point_boundary_ne_frontier

/-- info: 'Geospatial.DE9IM.existsUnique_describes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.existsUnique_describes

/-- info: 'Geospatial.DE9IM.Pattern.toDim_matches_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.Pattern.toDim_matches_area

/-- info: 'Geospatial.DE9IM.point_cell_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.point_cell_value

/-- info: 'Geospatial.DE9IM.area_II_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.area_II_value

/-- info: 'Geospatial.Examples.DimensionalCells.crossing_II' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.DimensionalCells.crossing_II

/-- info: 'Geospatial.Examples.DimensionalCells.collinear_II' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.DimensionalCells.collinear_II

/-- info: 'Geospatial.Examples.DimensionalCells.squares_II' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.DimensionalCells.squares_II

/-- info: 'Geospatial.Examples.DimensionalCells.point_point_II' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.DimensionalCells.point_point_II

/-- info: 'Geospatial.DE9IM.point_value_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.point_value_right

/-- info: 'Geospatial.DE9IM.line_value_left_ne_d2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.line_value_left_ne_d2

/-- info: 'Geospatial.DE9IM.line_value_right_ne_d2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.line_value_right_ne_d2

/-- info: 'Geospatial.DE9IM.line_line_II_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.line_line_II_cases

/-- info: 'Geospatial.Geometry.not_subset_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Geometry.not_subset_iff

/-- info: 'Geospatial.GeoSPARQL.Table2.disjoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.disjoint_iff

/-- info: 'Geospatial.GeoSPARQL.Table2.intersects_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.intersects_iff

/-- info: 'Geospatial.GeoSPARQL.Table2.touches_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.touches_iff

/-- info: 'Geospatial.GeoSPARQL.Table2.within_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.within_iff

/-- info: 'Geospatial.GeoSPARQL.Table2.contains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.contains_iff

/-- info: 'Geospatial.GeoSPARQL.Table2.equals_of_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.equals_of_holds

/-- info: 'Geospatial.GeoSPARQL.Table2.overlaps_area_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.overlaps_area_area

/-- info: 'Geospatial.GeoSPARQL.Table2.overlaps_line_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.overlaps_line_line

/-- info: 'Geospatial.GeoSPARQL.Table2.overlaps_point_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.overlaps_point_point

/-- info: 'Geospatial.GeoSPARQL.Table2.crosses_line_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.crosses_line_line

/-- info: 'Geospatial.GeoSPARQL.Table2.crosses_line_line_table6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.crosses_line_line_table6

/-- info: 'Geospatial.GeoSPARQL.Table2.crosses_line_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.crosses_line_area

/-- info: 'Geospatial.GeoSPARQL.Table2.crosses_point_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.crosses_point_line

/-- info: 'Geospatial.GeoSPARQL.Table2.crosses_point_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.crosses_point_area

/-- info: 'Geospatial.GeoSPARQL.Table2.equals_iff_of_kind_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.equals_iff_of_kind_ne

/-- info: 'Geospatial.GeoSPARQL.Table2.point_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.point_counterexample

/-- info: 'Geospatial.GeoSPARQL.Table2.ring_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.ring_counterexample

/-- info: 'Geospatial.GeoSPARQL.Table2.backtrack_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.backtrack_counterexample

/-- info: 'Geospatial.GeoSPARQL.Table2.equals_area_area_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.equals_area_area_iff

/-- info: 'Geospatial.GeoSPARQL.Table2.univ_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.GeoSPARQL.Table2.univ_counterexample

/-- info: 'Geospatial.SFA.interior_eq_carrier_diff_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.interior_eq_carrier_diff_boundary

/-- info: 'Geospatial.SFA.exterior_eq_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.exterior_eq_compl

/-- info: 'Geospatial.SFA.equals_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.equals_iff

/-- info: 'Geospatial.SFA.intersects_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.intersects_iff

/-- info: 'Geospatial.SFA.touches_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.touches_iff

/-- info: 'Geospatial.SFA.overlaps_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.overlaps_iff

/-- info: 'Geospatial.SFA.within_of_sf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.within_of_sf

/-- info: 'Geospatial.SFA.crosses_of_sf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.crosses_of_sf

/-- info: 'Geospatial.SFA.crosses_line_area_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.crosses_line_area_iff

/-- info: 'Geospatial.SFA.within_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.within_counterexample

/-- info: 'Geospatial.SFA.crosses_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.crosses_counterexample

/-- info: 'Geospatial.SFA.sfa_equals_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.sfa_equals_inconsistent

/-- info: 'Geospatial.SFA.sfa_within_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.sfa_within_inconsistent

/-- info: 'Geospatial.SFA.sfa_crosses_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.sfa_crosses_inconsistent

/-- info: 'Geospatial.SFA.crosses_line_area_patterns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.crosses_line_area_patterns

/-- info: 'Geospatial.SFA.equals_iff_jtsEquals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.equals_iff_jtsEquals

/-- info: 'Geospatial.SFA.sfaEquals_iff_jtsEquals_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.sfaEquals_iff_jtsEquals_and

/-- info: 'Geospatial.Prover.Claim.decide_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Prover.Claim.decide_iff

/-- info: 'Geospatial.Prover.Claim.holds_iff_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Prover.Claim.holds_iff_rows

/-- info: 'Geospatial.DE9IM.DimPattern.acceptsB_of_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.DimPattern.acceptsB_of_iff

/-- info: 'Geospatial.Examples.Prover.touches_of_borderMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Prover.touches_of_borderMatrix

/-- info: 'Geospatial.Examples.Prover.not_within_of_borderMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Prover.not_within_of_borderMatrix

/-- info: 'Geospatial.RCC8.Graph.mem_stated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Graph.mem_stated

/-- info: 'Geospatial.RCC8.Graph.no_model_of_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Graph.no_model_of_conflict

/-- info: 'Geospatial.RCC8.Graph.mem_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Graph.mem_allowed

/-- info: 'Geospatial.Examples.Validator.direct_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Validator.direct_verdict

/-- info: 'Geospatial.Examples.Validator.conflicting_has_no_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Validator.conflicting_has_no_model

/-- info: 'Geospatial.Examples.Validator.unrelatedConflict_has_no_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Validator.unrelatedConflict_has_no_model

/-- info: 'Geospatial.Prover.equals_iff_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Prover.equals_iff_rows

/-- info: 'Geospatial.Prover.allF_matches_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Prover.allF_matches_iff

/-- info: 'Geospatial.Prover.Claim.decide_kinds_irrel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Prover.Claim.decide_kinds_irrel

/-- info: 'Geospatial.Prover.Claim.decide_iff_of_kindFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Prover.Claim.decide_iff_of_kindFree

/-- info: 'Geospatial.Examples.Prover.equals_of_samePointMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Prover.equals_of_samePointMatrix

/-- info: 'Geospatial.Examples.Prover.crosses_of_crossingMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Prover.crosses_of_crossingMatrix

/-- info: 'Geospatial.Examples.Prover.overlaps_of_collinearMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Prover.overlaps_of_collinearMatrix

/-- info: 'Geospatial.Examples.Prover.not_crosses_of_collinearMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Prover.not_crosses_of_collinearMatrix

/-- info: 'Geospatial.RegularClosedRegion.touches_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RegularClosedRegion.touches_map_iff

/-- info: 'Geospatial.RCC8.Relation.holds_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Relation.holds_map_iff

/-- info: 'Geospatial.DE9IM.Pattern.matches_image_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.Pattern.matches_image_iff

/-- info: 'Geospatial.DE9IM.matrix_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.matrix_map

/-- info: 'Geospatial.DE9IM.DimPattern.matches_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.DimPattern.matches_map_iff

/-- info: 'Geospatial.Examples.Homeomorph.slid_squares_touch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Homeomorph.slid_squares_touch

/-- info: 'Geospatial.Examples.Homeomorph.map_A_C_only_po' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Homeomorph.map_A_C_only_po

/-- info: 'Geospatial.RCC8.eq_compose_of_realizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.eq_compose_of_realizable

/-- info: 'Geospatial.Examples.GenericSpace.line_only_ec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.GenericSpace.line_only_ec

/-- info: 'Geospatial.table_not_complete_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.table_not_complete_bool

/-- info: 'Geospatial.Examples.GenericSpace.squares_ec_in_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.GenericSpace.squares_ec_in_prod

/-- info: 'Geospatial.rcc8Complete_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.rcc8Complete_plane

/-- info: 'Geospatial.not_rcc8Complete_of_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.not_rcc8Complete_of_discrete

/-- info: 'Geospatial.RCC8Complete.homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8Complete.homeomorph

/-- info: 'Geospatial.RCC8.compose_eq_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.compose_eq_of_homeomorph

/-- info: 'Geospatial.not_rcc8Complete_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.not_rcc8Complete_bool

/-- info: 'Geospatial.rcc8Complete_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.rcc8Complete_of_isOpenEmbedding

/-- info: 'Geospatial.rcc8Complete_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.rcc8Complete_of_isOpen

/-- info: 'Geospatial.rcc8Complete_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.rcc8Complete_of_chartedSpace

/-- info: 'Geospatial.Examples.Manifold.sphere_rcc8Complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.Manifold.sphere_rcc8Complete

/-- info: 'Geospatial.rcc8Complete_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.rcc8Complete_real

/-- info: 'Geospatial.Line.cellRel_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Line.cellRel_holds

/-- info: 'Geospatial.Line.lineWitness_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Line.lineWitness_ok

/-- info: 'Geospatial.RCC8Complete.prod_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8Complete.prod_right

/-- info: 'Geospatial.RCC8Complete.prod_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8Complete.prod_left

/-- info: 'Geospatial.rcc8Complete_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.rcc8Complete_euclideanSpace

/-- info: 'Geospatial.rcc8Complete_euclideanSpace3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.rcc8Complete_euclideanSpace3

/-- info: 'Geospatial.not_ec_triangle_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.not_ec_triangle_real

/-- info: 'Geospatial.not_rcc8ConnectedComplete_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.not_rcc8ConnectedComplete_real

/-- info: 'Geospatial.rcc8ConnectedComplete_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.rcc8ConnectedComplete_plane

/-- info: 'Geospatial.RCC8ConnectedComplete.homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8ConnectedComplete.homeomorph

/-- info: 'Geospatial.RCC8ConnectedComplete.prod_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8ConnectedComplete.prod_right

/-- info: 'Geospatial.rcc8ConnectedComplete_euclideanSpace3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.rcc8ConnectedComplete_euclideanSpace3

/-- info: 'Geospatial.Cyc.cycRel_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Cyc.cycRel_holds

/-- info: 'Geospatial.Cyc.circleWitness_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Cyc.circleWitness_ok

/-- info: 'Geospatial.rcc8ConnectedComplete_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.rcc8ConnectedComplete_angle

/-- info: 'Geospatial.rcc8ConnectedComplete_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.rcc8ConnectedComplete_circle

/-- info: 'Geospatial.DE9IM.de9im_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.de9im_map

/-- info: 'Geospatial.DE9IM.CellPattern.matches_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.CellPattern.matches_map

/-- info: 'Geospatial.DE9IM.Pattern.toCell_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.Pattern.toCell_matches

/-- info: 'Geospatial.DE9IM.cubeDim_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.cubeDim_compatible

/-- info: 'Geospatial.DE9IM.planeDim_eq_cubeDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.planeDim_eq_cubeDim

/-- info: 'Geospatial.DE9IM.matrix_toWithBot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.matrix_toWithBot

/-- info: 'Geospatial.DE9IM.not_injOn_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.not_injOn_square

/-- info: 'Geospatial.DE9IM.Space3.cubeDim_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.Space3.cubeDim_segment

/-- info: 'Geospatial.DE9IM.Space3.cubeDim_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.Space3.cubeDim_square

/-- info: 'Geospatial.DE9IM.Space3.de9im_ball_ball_II' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM.Space3.de9im_ball_ball_II

/-- info: 'Geospatial.RCC8.Graph.propagateCheck_entailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Graph.propagateCheck_entailed

/-- info: 'Geospatial.RCC8.Graph.propagateCheck_possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Graph.propagateCheck_possible

/-- info: 'Geospatial.RCC8.Graph.propagateCheck_contradictory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.RCC8.Graph.propagateCheck_contradictory

/-- info: 'Geospatial.Examples.PathConsistency.hierarchy4_entails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.PathConsistency.hierarchy4_entails

/-- info: 'Geospatial.Examples.PathConsistency.cycle4_unsatisfiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.PathConsistency.cycle4_unsatisfiable

/-- info: 'Geospatial.SimplePolygonBridge.interior_toRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SimplePolygonBridge.interior_toRegion

/-- info: 'Geospatial.SimplePolygonBridge.closure_interior_toRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SimplePolygonBridge.closure_interior_toRegion

/-- info: 'Geospatial.SimplePolygonBridge.boundary_toRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SimplePolygonBridge.boundary_toRegion

/-- info: 'Geospatial.SimplePolygonBridge.exterior_toRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SimplePolygonBridge.exterior_toRegion

/-- info: 'Geospatial.pointPolygonMatrixI_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.pointPolygonMatrixI_eq

/-- info: 'Geospatial.pointPolygonClaimI_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.pointPolygonClaimI_iff

/-- info: 'Geospatial.IRect.rcc8_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.IRect.rcc8_holds

/-- info: 'Geospatial.intersectTestI_iff_intersects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.intersectTestI_iff_intersects

/-- info: 'Geospatial.Examples.ComputationalPolygon.point_1_1_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.ComputationalPolygon.point_1_1_matrix

/-- info: 'Geospatial.Examples.ComputationalPolygon.point_2_0_touches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.ComputationalPolygon.point_2_0_touches

/-- info: 'Geospatial.Examples.ComputationalPolygon.rectA_ec_rectB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.ComputationalPolygon.rectA_ec_rectB

/-- info: 'Geospatial.SFA.SFGeometry.existsUnique_stratum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.SFGeometry.existsUnique_stratum

/-- info: 'Geospatial.SFA.SFPolygon.boundary_subset_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.SFPolygon.boundary_subset_carrier

/-- info: 'Geospatial.SFA.SFGeometry.empty_not_matches_jtsEquals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.SFGeometry.empty_not_matches_jtsEquals

/-- info: 'Geospatial.SFA.SFGeometry.mod2_shared_endpoint_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.SFGeometry.mod2_shared_endpoint_cancels

/-- info: 'Geospatial.SFA.SFGeometry.multiPoint_dup_valid_not_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.SFGeometry.multiPoint_dup_valid_not_simple

/-- info: 'Geospatial.SFA.SFGeometry.collection_naive_strata_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.SFA.SFGeometry.collection_naive_strata_overlap

/-- info: 'Geospatial.Space2D3D.dist_embedPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.dist_embedPlane

/-- info: 'Geospatial.Space2D3D.embedPlaneHomeomorph_rcc8_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.embedPlaneHomeomorph_rcc8_iff

/-- info: 'Geospatial.Space2D3D.interior_embedPlane_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.interior_embedPlane_eq_empty

/-- info: 'Geospatial.Space2D3D.ambient_touches_embedPlane_iff_intersects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.ambient_touches_embedPlane_iff_intersects

/-- info: 'Geospatial.Space2D3D.disjoint_of_projXY_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.disjoint_of_projXY_disjoint

/-- info: 'Geospatial.Space2D3D.dist_embedGraph_le_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.dist_embedGraph_le_of_lipschitz

/-- info: 'Geospatial.Space2D3D.embedGraphHomeomorph_rcc8_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.embedGraphHomeomorph_rcc8_iff

/-- info: 'Geospatial.Space2D3D.extrude_dc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.extrude_dc_iff

/-- info: 'Geospatial.Space2D3D.extrude_ec_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.extrude_ec_iff

/-- info: 'Geospatial.Space2D3D.extrude_tpp_of_ntpp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.extrude_tpp_of_ntpp

/-- info: 'Geospatial.Space2D3D.extrude_ntpp_of_strict_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.extrude_ntpp_of_strict_heights

/-- info: 'Geospatial.Space2D3D.counterexample_overpass_roads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.counterexample_overpass_roads

/-- info: 'Geospatial.Space2D3D.counterexample_building_floors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.counterexample_building_floors

/-- info: 'Geospatial.Space2D3D.counterexample_adjacent_2d_disjoint_3d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.counterexample_adjacent_2d_disjoint_3d

/-- info: 'Geospatial.Space2D3D.counterexample_projection_loses_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Space2D3D.counterexample_projection_loses_topology

/-- info: 'Geospatial.DE9IM3D.rcc8_existsUnique_any_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM3D.rcc8_existsUnique_any_space

/-- info: 'Geospatial.DE9IM3D.rcc8_compose_eq_table_E3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM3D.rcc8_compose_eq_table_E3

/-- info: 'Geospatial.DE9IM3D.rcc8ConnectedComplete_E3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM3D.rcc8ConnectedComplete_E3

/-- info: 'Geospatial.DE9IM3D.solid3D_II_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM3D.solid3D_II_cases

/-- info: 'Geospatial.DE9IM3D.dc_iff_de9im3D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM3D.dc_iff_de9im3D

/-- info: 'Geospatial.DE9IM3D.ec_iff_de9im3D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM3D.ec_iff_de9im3D

/-- info: 'Geospatial.DE9IM3D.po_iff_de9im3D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM3D.po_iff_de9im3D

/-- info: 'Geospatial.DE9IM3D.solid3D_ec_face_BB_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM3D.solid3D_ec_face_BB_eq_two

/-- info: 'Geospatial.DE9IM3D.solid3D_ec_vertex_BB_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.DE9IM3D.solid3D_ec_vertex_BB_eq_zero

/-- info: 'Geospatial.Partition.SpatialPartition.existsUnique_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.SpatialPartition.existsUnique_cell

/-- info: 'Geospatial.Partition.SpatialPartition.innerApprox_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.SpatialPartition.innerApprox_subset

/-- info: 'Geospatial.Partition.SpatialPartition.subset_outerApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.SpatialPartition.subset_outerApprox

/-- info: 'Geospatial.Partition.SpatialPartition.disjoint_of_outerCover_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.SpatialPartition.disjoint_of_outerCover_disjoint

/-- info: 'Geospatial.Partition.SpatialPartition.within_of_outerCover_subset_innerCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.SpatialPartition.within_of_outerCover_subset_innerCover

/-- info: 'Geospatial.Partition.HierarchicalPartition.parent_eq_iUnion_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.HierarchicalPartition.parent_eq_iUnion_children

/-- info: 'Geospatial.Partition.HierarchicalPartition.outerApprox_antitone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.HierarchicalPartition.outerApprox_antitone

/-- info: 'Geospatial.Partition.HierarchicalPartition.innerApprox_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.HierarchicalPartition.innerApprox_monotone

/-- info: 'Geospatial.Partition.dyadicHierarchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.dyadicHierarchy

/-- info: 'Geospatial.Partition.closedCell_adjacent_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.closedCell_adjacent_overlap

/-- info: 'Geospatial.Partition.counterexample_resolution_information_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.counterexample_resolution_information_loss

/-- info: 'Geospatial.Partition.counterexample_same_cell_not_intersects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.counterexample_same_cell_not_intersects

/-- info: 'Geospatial.Partition.counterexample_outerCover_subset_not_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Partition.counterexample_outerCover_subset_not_within

/-- info: 'Geospatial.Spaces.rcc8Complete_S2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.rcc8Complete_S2

/-- info: 'Geospatial.Spaces.rcc8ConnectedComplete_S2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.rcc8ConnectedComplete_S2

/-- info: 'Geospatial.Spaces.rcc8ConnectedComplete_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.rcc8ConnectedComplete_of_chartedSpace

/-- info: 'Geospatial.Spaces.interior_inclS2_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.interior_inclS2_eq_empty

/-- info: 'Geospatial.Spaces.ambient_touches_inclS2_iff_intersects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.ambient_touches_inclS2_iff_intersects

/-- info: 'Geospatial.Spaces.counterexample_radialProj_not_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.counterexample_radialProj_not_disjoint

/-- info: 'Geospatial.Spaces.stereoHomeomorph_rcc8_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.stereoHomeomorph_rcc8_iff

/-- info: 'Geospatial.Spaces.stereoHomeomorph_de9im_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.stereoHomeomorph_de9im_eq

/-- info: 'Geospatial.Spaces.counterexample_stereo_not_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.counterexample_stereo_not_isometry

/-- info: 'Geospatial.Spaces.isOpenEmbedding_stereoEmbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.isOpenEmbedding_stereoEmbed

/-- info: 'Geospatial.Spaces.intrinsic_dim_S2_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.intrinsic_dim_S2_eq_two

/-- info: 'Geospatial.Spaces.ambient_dim_S2_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.ambient_dim_S2_eq_two

/-- info: 'Geospatial.Spaces.intrinsic_po_but_ambient_touches_S2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.intrinsic_po_but_ambient_touches_S2

/-- info: 'Geospatial.Spaces.intrinsic_po_but_ambient_touches_E2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.intrinsic_po_but_ambient_touches_E2

/-- info: 'Geospatial.Spaces.counterexample_underground_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.counterexample_underground_structure

/-- info: 'Geospatial.Spaces.local_projection_topology_vs_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.local_projection_topology_vs_metric

/-- info: 'Geospatial.Spaces.terrain25D_justification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.terrain25D_justification

/-- info: 'Geospatial.Spaces.spherical_existsUnique_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.spherical_existsUnique_cell

/-- info: 'Geospatial.Spaces.spherical_disjoint_of_outerCover_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.spherical_disjoint_of_outerCover_disjoint

/-- info: 'Geospatial.Spaces.spherical_outerApprox_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.spherical_outerApprox_antitone

/-- info: 'Geospatial.Spaces.counterexample_spherical_resolution_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.counterexample_spherical_resolution_loss

/-- info: 'Geospatial.Spaces.counterexample_spherical_same_cell_not_intersects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.counterexample_spherical_same_cell_not_intersects

/-- info: 'Geospatial.IRect.rcc8_holds_S2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.IRect.rcc8_holds_S2

/-- info: 'Geospatial.Spaces.IBox3.intersectsB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.IBox3.intersectsB_iff

/-- info: 'Geospatial.Spaces.IBox3.rcc8_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.IBox3.rcc8_holds

/-- info: 'Geospatial.Examples.ThreeSpaces.sphere_west_ec_east' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.ThreeSpaces.sphere_west_ec_east

/-- info: 'Geospatial.Examples.ThreeSpaces.space3_floor1_ec_floor2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.ThreeSpaces.space3_floor1_ec_floor2

/-- info: 'Geospatial.Examples.ThreeSpaces.space3_vault_ntpp_floor1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Examples.ThreeSpaces.space3_vault_ntpp_floor1

/-- info: 'Geospatial.World.Constraint.holds_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.Constraint.holds_image

/-- info: 'Geospatial.World.valid_image_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.valid_image_equiv

/-- info: 'Geospatial.World.deformation_breaks_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.deformation_breaks_disjoint

/-- info: 'Geospatial.World.free_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.free_mono

/-- info: 'Geospatial.World.disjoint_free_occupied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.disjoint_free_occupied

/-- info: 'Geospatial.World.cobs_eq_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.cobs_eq_sub

/-- info: 'Geospatial.World.mem_cobs_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.mem_cobs_iff

/-- info: 'Geospatial.World.visible_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.visible_comm

/-- info: 'Geospatial.World.Visible.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.Visible.mono

/-- info: 'Geospatial.World.not_visible_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.not_visible_of_mem

/-- info: 'Geospatial.World.visible_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.visible_segment

/-- info: 'Geospatial.World.disjoint_image_of_clearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.disjoint_image_of_clearance

/-- info: 'Geospatial.World.clearance_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.clearance_sharp

/-- info: 'Geospatial.World.free_not_preconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.free_not_preconnected

/-- info: 'Geospatial.Network.walkLength_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Network.walkLength_nonneg

/-- info: 'Geospatial.Network.dist_le_walkLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Network.dist_le_walkLength

/-- info: 'Geospatial.Network.walkLength_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Network.walkLength_append

/-- info: 'Geospatial.Network.walkLength_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Network.walkLength_reverse

/-- info: 'Geospatial.Network.not_reachable_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Network.not_reachable_bot

/-- info: 'Geospatial.World.Sep.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.Sep.disjoint

/-- info: 'Geospatial.World.Sep.image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.Sep.image

/-- info: 'Geospatial.World.Sep.image_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.Sep.image_isometry

/-- info: 'Geospatial.World.sep_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.sep_run

/-- info: 'Geospatial.World.disjoint_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.disjoint_run

/-- info: 'Geospatial.World.sep_run_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.sep_run_uniform

/-- info: 'Geospatial.World.disjoint_run_of_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.disjoint_run_of_summable

/-- info: 'Geospatial.World.violation_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.violation_subset

/-- info: 'Geospatial.World.violation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.violation_le

/-- info: 'Geospatial.World.violation_le_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.violation_le_integral

/-- info: 'Geospatial.World.within_of_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.within_of_margin

/-- info: 'Geospatial.World.touch_unstable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.touch_unstable

/-- info: 'Geospatial.World.zero_clearance_unstable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.zero_clearance_unstable

/-- info: 'Geospatial.World.discrete_free_not_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.discrete_free_not_continuous

/-- info: 'Geospatial.World.free_near_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.World.free_near_sample


/-- info: 'Geospatial.Spaces.RationalStereographic.denseRange_rationalSphericalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.RationalStereographic.denseRange_rationalSphericalPoint

/-- info: 'Geospatial.Spaces.RationalStereographic.rationalSphericalPoint_hasRationalCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geospatial.Spaces.RationalStereographic.rationalSphericalPoint_hasRationalCoordinates
