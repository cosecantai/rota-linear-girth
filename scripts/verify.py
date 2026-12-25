"""Build the library, enforce the axiom allowlist, and replay local declarations."""

import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "RotaHighGirth"
REQUIRED = {
    "RotaHighGirth.Growing.linearGirthGrid",
    "RotaHighGirth.Growing.linearGirthCircuits",
    "RotaHighGirth.Growing.spreadInputs",
    "RotaHighGirth.Growing.exactSizeTest",
    "RotaHighGirth.Growing.ESpread.initial",
    "RotaHighGirth.Growing.ESpread.prescribe",
    "RotaHighGirth.Growing.ESpread.suitable_many",
    "RotaHighGirth.Growing.ESpread.groupedMoves",
    "RotaHighGirth.Growing.ESpread.improveLight",
    "RotaHighGirth.Growing.ESpread.installation",
    "RotaHighGirth.Growing.ESpread.shortRepairs",
    "RotaHighGirth.Growing.ESpread.repairAll",
    "RotaHighGirth.Growing.ESpread.finiteSpread",
    "RotaHighGirth.Growing.ESpread.linearGirthGrid",
    "RotaHighGirth.Growing.ESpread.density",
    "RotaHighGirth.Growing.ESpread.exteriorBounds",
    "RotaHighGirth.Growing.ESpread.budgets",
    "RotaHighGirth.Growing.ESpread.exponential",
    "RotaHighGirth.Growing.ESpread.tupleRoom",
    "RotaHighGirth.Growing.ESpread.chainResult",
    "RotaHighGirth.Growing.ESpread.directResult",
    "RotaHighGirth.Growing.ESpread.executeChoices",
    "RotaHighGirth.Growing.ESpread.stableSides",
    "RotaHighGirth.Growing.ESpread.splitRows",
    "RotaHighGirth.Growing.concentratedLinearGrid",
    "RotaHighGirth.Growing.finiteConcentrated",
    "RotaHighGirth.Growing.LockedPartition.recover",
    "RotaHighGirth.Growing.fixedEntrySearch",
    "RotaHighGirth.Growing.arrangeTermination",
    "RotaHighGirth.Growing.makePlacement",
    "RotaHighGirth.Growing.spreadLinearOmissions",
    "RotaHighGirth.Growing.noLargeShortfall",
    "RotaHighGirth.Growing.exceptionalTermination",
    "RotaHighGirth.Growing.noExceptionalGrid",
    "RotaHighGirth.Growing.Loss.finiteOverlapRankLossGrid",
    "RotaHighGirth.Growing.Loss.overlapRankLossGrid",
    "RotaHighGirth.Growing.Loss.uniformRankLossGrid",
    "RotaHighGirth.Growing.Loss.improvingPath",
    "RotaHighGirth.Growing.Loss.obstructionBound",
    "RotaHighGirth.Growing.Loss.twoStage",
    "RotaHighGirth.Growing.Loss.interval",
    "RotaHighGirth.Growing.Loss.clearance",
    "RotaHighGirth.Growing.Loss.sumMarginal",
    "RotaHighGirth.Growing.Loss.Test.rare",
    "RotaHighGirth.Growing.Loss.simultaneous",
    "RotaHighGirth.Growing.Loss.moment",
    "RotaHighGirth.Growing.Loss.supplyRare",
    "RotaHighGirth.Growing.Loss.encode",
    "RotaHighGirth.Growing.Loss.initialSupply",
    "RotaHighGirth.Growing.Loss.Bounds.risk",
    "RotaHighGirth.Growing.Loss.parameters",
    "RotaHighGirth.Growing.Loss.Frozen.fill",
    "RotaHighGirth.Growing.Loss.initialGrid",
    "RotaHighGirth.Growing.Loss.frozenColumns",
    "RotaHighGirth.Growing.Loss.noLongChain",
    "RotaHighGirth.Marked.markedBases",
    "RotaHighGirth.Marked.partitionMarked",
    "RotaHighGirth.Exclusions.exchangeAllowed",
    "RotaRectangular.Capacity.augment",
    "RotaRectangular.Capacity.cappedBases",
    "RotaRectangular.Capacity.capThree",

    "RotaHighGirth.Growing.lossReservation",
    "RotaHighGirth.Growing.markedProjection",
    "RotaHighGirth.Growing.projectionCost",
    "RotaHighGirth.Growing.meanThreshold",
    "RotaHighGirth.Growing.departuresOfFrequency",
    "RotaHighGirth.Growing.meanGrid",
    "RotaHighGirth.Growing.nearGrid",
    "RotaHighGirth.Growing.nearPowersGrowth",
    "RotaHighGirth.Growing.nearPowersGrid",
    "RotaHighGirth.Growing.arbitraryOverlapGrid",
    "RotaHighGirth.Growing.uniformOverlapGrid",
    "RotaHighGirth.Growing.spreadThresholds",
    "RotaHighGirth.Growing.eventuallySpreadThresholds",
    "RotaHighGirth.Growing.arbitraryGrid",
    "RotaHighGirth.Growing.dichotomy",
    "RotaHighGirth.Growing.highSpread",
    "RotaHighGirth.Growing.LargeParameters.full",
    "RotaHighGirth.Growing.largeParameters",
    "RotaHighGirth.Growing.firstPartner",
    "RotaHighGirth.Growing.Fitted.third",
    "RotaHighGirth.Growing.Balanced.impossible",
    "RotaHighGirth.Growing.Balanced.amplify",
    "RotaHighGirth.Growing.Fitted.transfer",
    "RotaHighGirth.Growing.Best.near",
    "RotaHighGirth.Growing.balanceHeavy",
    "RotaHighGirth.Growing.thirdOrientation",
    "RotaHighGirth.Growing.ThirdMargins.impossible",
    "RotaHighGirth.Growing.minimizeDistance",
    "RotaHighGirth.Growing.Request.extend",
    "RotaHighGirth.Growing.Request.spreadInitial",
    "RotaHighGirth.Growing.Request.fill",
    "RotaHighGirth.Growing.Request.reservePairs",
    "RotaHighGirth.Growing.Request.schedule",
    "RotaHighGirth.Growing.Request.extendPrivate",
    "RotaHighGirth.Growing.lowSpreadGrid",
    "RotaHighGirth.Growing.lowSpread",
    "RotaHighGirth.Growing.ExceptionalData.full",
    "RotaHighGirth.Growing.exceptionalData",
    "RotaHighGirth.Growing.ExceptionalData.budget",
    "RotaHighGirth.Growing.ExceptionalData.prepare",
    "RotaHighGirth.Growing.PartialRows.special",
    "RotaHighGirth.Growing.PartialRows.intermediate",
    "RotaHighGirth.Growing.reserveExact",
    "RotaHighGirth.Growing.Request.extendGrouped",
    "RotaHighGirth.Growing.Request.chooseGroups",
    "RotaHighGirth.Growing.Palette.recolour",
    "RotaHighGirth.Growing.Request.recolour",
    "RotaHighGirth.Growing.Request.groupRisk",
    "RotaHighGirth.Growing.Request.extendShort",
    "RotaHighGirth.Growing.referenceGrid",
    "RotaHighGirth.Growing.concentrated",
    "RotaHighGirth.Growing.permissionGrid",
    "RotaHighGirth.Growing.permissionPartition",
    "RotaHighGirth.Growing.Permission.patternBound",
    "RotaHighGirth.Growing.Permission.chooseColumnMasks",
    "RotaHighGirth.Growing.Permission.markedPartition",
    "RotaHighGirth.Growing.denseGrid",
    "RotaHighGirth.Growing.denseClasses",
    "RotaHighGirth.Growing.PartialRows.placeWithExceptions",
    "RotaHighGirth.Growing.splitFrequencyGrid",
    "RotaHighGirth.Growing.splitFrequency",
    "RotaHighGirth.Growing.smallCoreTests",
    "RotaHighGirth.Growing.resilientCore",
    "RotaHighGirth.Growing.placeRare",
    "RotaHighGirth.Growing.Permission.Violation.record",
    "RotaHighGirth.Growing.Permission.coordinatesExist",
    "RotaHighGirth.Growing.frequentGrid",
    "RotaHighGirth.Growing.frequent",
    "RotaHighGirth.Growing.PartialRows.afterPermutation",
    "RotaHighGirth.Growing.PartialRows.placeSparse",
    "RotaHighGirth.Growing.PartialRows.realize",
    "RotaHighGirth.Growing.unequalTriangles",
    "RotaHighGirth.Growing.triangleInput",
    "BKLOT.cor16_ablp",
    "RotaSmallExcess.thresholdOfCor16",
    "RotaHighGirth.boundedGrid",
    "RotaHighGirth.Growing.boundedGrid",
    "RotaHighGirth.Growing.overlapGrid",
    "RotaHighGirth.Growing.fifthGrid",
    "RotaHighGirth.Growing.simplifiedGrid",
    "RotaHighGirth.Growing.completeColumns",
    "RotaHighGirth.Growing.allocate",
    "RotaHighGirth.Growing.arrangeExceptional",
    "RotaHighGirth.Growing.enoughHits",
    "RotaHighGirth.Growing.projectAndArrange",
    "RotaHighGirth.Growing.completeAfterPermutation",
    "RotaHighGirth.Growing.exceptionalProjection",
    "RotaHighGirth.spreadGrid",
    "RotaHighGirth.concentration",
    "RotaHighGirth.farCorollary",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_axioms(output):
    source = Path("Audit.lean").read_text()
    expected = re.findall(r"^#print axioms (\S+)", source, re.M)
    if not REQUIRED.issubset(expected):
        raise ValueError(f"Missing required audit(s) {REQUIRED.difference(expected)}")
    reports = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
        output, re.M,
    )
    if sorted(expected) != sorted(name for name, _ in reports):
        raise ValueError("Missing or unexpected axiom reports")
    for name, axioms in reports:
        extra = {x.strip() for x in axioms.split(",") if x.strip()} - ALLOWED
        if extra:
            raise ValueError(f"{name} uses additional axioms {sorted(extra)}")
    print(f"Axiom check passed for {len(reports)} declarations.", flush=True)


def module_order():
    """Visit every local Lean source in dependency order, including vendored proofs."""
    sources = {LIBRARY: Path(LIBRARY + ".lean")}
    for root in (Path(LIBRARY), Path("vendor")):
        for path in root.rglob("*.lean"):
            rel = path.relative_to(root) if root.name == "vendor" else path
            sources[".".join(rel.with_suffix("").parts)] = path
    order = []

    def visit(name):
        if name in order:
            return
        for dep in re.findall(r"^(?:public |private |meta )*import (?:all )?(\S+)",
                              sources[name].read_text(), re.M):
            if dep in sources:
                visit(dep)
        order.append(name)

    visit(LIBRARY)
    unused = set(sources) - set(order)
    if unused:
        raise ValueError(f"Unreachable modules {sorted(unused)}")
    return order


if __name__ == "__main__":
    os.chdir(ROOT)
    subprocess.run(["lake", "build"], check=True)
    audit = subprocess.run(["lake", "env", "lean", "Audit.lean"],
                           stdout=subprocess.PIPE, text=True)
    sys.stdout.write(audit.stdout)
    audit.check_returncode()
    check_axioms(audit.stdout)
    subprocess.run(["lake", "env", "lean", "--run", "scripts/Replay.lean", *module_order()],
                   check=True)
