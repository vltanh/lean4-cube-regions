module

public meta import Lean.Elab.Command
import all Palomar.Three.Solution
import all ThreeCube
import all ThreeCube.Common.BoxGeometry
import all ThreeCube.Common.CubePolyhedron
import all ThreeCube.Common.Polyhedron
import all ThreeCube.Common.SeparatingHeight
import all ThreeCube.Common.SingleBoundary
import all ThreeCube.Defs
import all ThreeCube.Three.Escher.EscherCube
import all ThreeCube.Three.Escher.Exact
import all ThreeCube.Three.Escher.Exterior
import all ThreeCube.Three.Escher.Sharpness
import all ThreeCube.Three.Escher.WitnessMasks
import all ThreeCube.Three.Maximum
import all ThreeCube.Three.Polytope.MayerVietorisRank
import all ThreeCube.Three.Polytope.PairContact
import all ThreeCube.Three.Polytope.RegionBound
import all ThreeCube.Three.Polytope.UpperGeometry
import all ThreeCube.Three.UpperBound.ConvexCoverBound
import all ThreeCube.Three.UpperBound.Count
import all ThreeCube.Three.UpperBound.EdgeGap
import all ThreeCube.Three.UpperBound.EdgeReach
import all ThreeCube.Three.UpperBound.Forest
import all ThreeCube.Three.UpperBound.RegionAssembly
import all ThreeCube.Three.UpperBound.SingleCount
import all ThreeCube.Three.UpperBound.Transport

/-! Check the axioms of every declaration in the library and the Palomar solution.
Run with `lake env lean scripts/Audit.lean` from the project root. -/

open Lean Elab Command

elab "#audit" : command => do
  let env ← getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut failures : Array MessageData := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`ThreeCube).isPrefixOf m || m == `Palomar.Three.Solution then
      for decl in data.constNames do
        let axioms ← liftCoreM (collectAxioms decl)
        let unexpected := axioms.filter (!permitted.contains ·)
        unless unexpected.isEmpty do
          failures := failures.push m!"{decl}: {unexpected}"
  unless failures.isEmpty do
    throwError m!"Unexpected axioms:\n{MessageData.joinSep failures.toList (m!"\n")}"
  logInfo "All library and Solution declarations use only the permitted axioms."

#audit
