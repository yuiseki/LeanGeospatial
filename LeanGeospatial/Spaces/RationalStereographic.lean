import LeanGeospatial.Spaces.IntrinsicVsAmbient
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Perfect

/-!
# Rational points on the unit sphere

The inverse stereographic chart already defined in `Spaces.Maps` sends rational
plane parameters to points with rational coordinates. This file proves that
these points are dense in the whole unit sphere, including the omitted north
pole. The proof reuses the existing chart and its homeomorphism rather than
introducing a second stereographic map.
-/

open Topology Set
open Geospatial.Spaces

namespace Geospatial.Spaces.RationalStereographic

local instance sphereConnected : ConnectedSpace S2 := by
  apply Subtype.connectedSpace
  have hfin : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hrank : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank]
    norm_num [hfin]
  exact isConnected_sphere hrank 0 (by norm_num)

local instance sphereNontrivial : Nontrivial S2 :=
  ⟨⟨northPole, southPole, northPole_ne_southPole⟩⟩

/-- The plane point whose two coordinates are rational parameters. -/
def rationalPlanePoint (q : Fin 2 → ℚ) : E2 :=
  WithLp.toLp 2 (fun i => (q i : ℝ))

private theorem denseRange_rationalPlanePoint : DenseRange rationalPlanePoint := by
  have hpi : DenseRange (Pi.map (fun _ : Fin 2 => ((↑) : ℚ → ℝ))) := by
    apply DenseRange.piMap
    intro i
    exact Rat.denseRange_cast
  have hsurj : Function.Surjective (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.surjective
  exact (Function.Surjective.denseRange hsurj).comp hpi (PiLp.continuous_toLp 2 _)

private theorem denseRange_stereoEmbed : DenseRange stereoEmbed := by
  have hpunct : Dense {x : S2 | x ≠ northPole} := by
    change Dense ({(northPole : S2)}ᶜ)
    exact dense_compl_singleton northPole
  have hsub : DenseRange (fun p : PuncturedS2 => (p : S2)) :=
    denseRange_subtype_val.mpr hpunct
  have hsymm : DenseRange stereoHomeomorph.symm :=
    Function.Surjective.denseRange stereoHomeomorph.symm.surjective
  have hcomp := hsub.comp hsymm continuous_subtype_val
  change DenseRange (fun q : E2 => (stereoInv q).1) at hcomp
  exact hcomp

/-- A sphere point obtained from a pair of rational stereographic parameters. -/
noncomputable def rationalSphericalPoint (q : Fin 2 → ℚ) : S2 :=
  stereoEmbed (rationalPlanePoint q)

/-- Every point on `S²`, including the omitted pole, is a limit of points with
rational stereographic parameters. -/
theorem denseRange_rationalSphericalPoint : DenseRange rationalSphericalPoint := by
  exact denseRange_stereoEmbed.comp denseRange_rationalPlanePoint
    isOpenEmbedding_stereoEmbed.continuous

/-- A point of `S²` has rational Cartesian coordinates. -/
def HasRationalCoordinates (p : S2) : Prop :=
  ∀ i : Fin 3, ∃ r : ℚ, (p : E3) i = r

/-- The inverse stereographic formula preserves rational coordinates. -/
theorem rationalSphericalPoint_hasRationalCoordinates (q : Fin 2 → ℚ) :
    HasRationalCoordinates (rationalSphericalPoint q) := by
  intro i
  fin_cases i
  · refine ⟨2 * q 0 / (q 0 ^ 2 + q 1 ^ 2 + 1), ?_⟩
    simp [rationalSphericalPoint, rationalPlanePoint, stereoEmbed,
      stereoInv, Geospatial.Point2D.x, Geospatial.Point2D.y]
  · refine ⟨2 * q 1 / (q 0 ^ 2 + q 1 ^ 2 + 1), ?_⟩
    simp [rationalSphericalPoint, rationalPlanePoint, stereoEmbed,
      stereoInv, Geospatial.Point2D.x, Geospatial.Point2D.y]
  · refine ⟨(q 0 ^ 2 + q 1 ^ 2 - 1) / (q 0 ^ 2 + q 1 ^ 2 + 1), ?_⟩
    simp [rationalSphericalPoint, rationalPlanePoint, stereoEmbed,
      stereoInv, Geospatial.Point2D.x, Geospatial.Point2D.y]

end Geospatial.Spaces.RationalStereographic
