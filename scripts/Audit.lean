module

public meta import Lean.Elab.Command
import all Palomar.Three.Solution
import all CubeRegions
import all CubeRegions.Common.BoxGeometry
import all CubeRegions.Common.CubePolyhedron
import all CubeRegions.Common.Polyhedron
import all CubeRegions.Common.SeparatingHeight
import all CubeRegions.Common.SingleBoundary
import all CubeRegions.Defs
import all CubeRegions.Four.BaseRanks
import all CubeRegions.Four.Certificate
import all CubeRegions.Four.CertificateCircuits
import all CubeRegions.Four.CertificateLabels
import all CubeRegions.Four.CertificatePairs
import all CubeRegions.Four.CertificatePatches
import all CubeRegions.Four.CertificateSound
import all CubeRegions.Four.CertificateTypes
import all CubeRegions.Four.ComponentCount
import all CubeRegions.Four.FixedTriple
import all CubeRegions.Four.Incidence
import all CubeRegions.Four.PatchCover
import all CubeRegions.Four.RecordCover
import all CubeRegions.Four.RecordCubes
import all CubeRegions.Four.Upper
import all CubeRegions.Three.Escher.EscherCube
import all CubeRegions.Three.Escher.Exact
import all CubeRegions.Three.Escher.Exterior
import all CubeRegions.Three.Escher.Sharpness
import all CubeRegions.Three.Escher.WitnessMasks
import all CubeRegions.Three.Maximum
import all CubeRegions.Three.Polytope.MayerVietorisRank
import all CubeRegions.Three.Polytope.PairContact
import all CubeRegions.Three.Polytope.RegionBound
import all CubeRegions.Three.Polytope.UpperGeometry
import all CubeRegions.Three.UpperBound.ConvexCoverBound
import all CubeRegions.Three.UpperBound.Count
import all CubeRegions.Three.UpperBound.EdgeGap
import all CubeRegions.Three.UpperBound.EdgeReach
import all CubeRegions.Three.UpperBound.Forest
import all CubeRegions.Three.UpperBound.RegionAssembly
import all CubeRegions.Three.UpperBound.SingleCount
import all CubeRegions.Three.UpperBound.Transport

/-! Check the axioms of every declaration in the library and the Palomar solution.
Run with `lake env lean scripts/Audit.lean` from the project root. -/

open Lean Elab Command

elab "#audit" : command => do
  let env ← getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut failures : Array MessageData := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`CubeRegions).isPrefixOf m || m == `Palomar.Three.Solution then
      for decl in data.constNames do
        let axioms ← liftCoreM (collectAxioms decl)
        let unexpected := axioms.filter (!permitted.contains ·)
        unless unexpected.isEmpty do
          failures := failures.push m!"{decl}: {unexpected}"
  unless failures.isEmpty do
    throwError m!"Unexpected axioms:\n{MessageData.joinSep failures.toList (m!"\n")}"
  logInfo "All library and Solution declarations use only the permitted axioms."

#audit
