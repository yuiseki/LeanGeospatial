# Coverage ledger: spatial worlds (scenes, free space, visibility)

Validity of whole scenes rather than single relations. Status:
**Complete**, **Partial**, **Counterexample**, **Not Started**, **Blocked**.
Module `LeanGeospatial/World/Scene.lean`.

| # | Topic | Status | Main names | Limitations |
| --- | --- | --- | --- | --- |
| W1 | Scenes as families of regions; validity as satisfaction of explicit constraints | Complete | `Constraint`, `Constraint.holds`, `Valid` | constraint language: within, disjoint, intersects, covered-by, nonempty |
| W2 | Overlap, containment and contact allowed in valid scenes | Complete | example in `Scene.lean` | |
| W3 | Invariance under a common bijection (rigid motion, homeomorphism) | Complete | `Constraint.holds_image`, `valid_image_equiv` | |
| W4 | Local deformations can break relations | Counterexample | `deformation_breaks_disjoint` | sufficient conditions for local deformations (e.g. small displacement with positive clearance) not formalised |
| W5 | Occupied and free space | Partial | `occupied`, `free`, `free_mono`, `disjoint_free_occupied` | path connectivity, clearance and reachability not formalised |
| W6 | Configuration obstacle for translations = Minkowski difference | Complete | `cobs`, `cobs_eq_sub`, `mem_cobs_iff` | rotations, swept volume, dynamic feasibility not modelled |
| W7 | Visibility and occlusion (set-theoretic) | Partial | `Visible`, `visible_comm`, `Visible.mono`, `not_visible_of_mem`, `visible_segment` | first-hit surface, depth order, camera frustum not formalised |
| W8 | RCC8 constraint networks: soundness of path consistency | Complete (existing) | `Graph.propagateCheck_entailed`, `Graph.propagateCheck_possible` | realisability (constructing geometry) and incompleteness for disjunctive networks not formalised |
| W9 | Spatial networks (embedded graphs, planarity, network distance) | Not Started | — | |
