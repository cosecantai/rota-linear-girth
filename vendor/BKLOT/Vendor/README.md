# Vendored files

Copied from the author's BKLO engine (Erdős #81 series, Paper III; public freeze
`preprints/PAPER_III/05_formalization/lean_v1.4_freeze/BKLO/` in
github.com/jtraverso/erdos-81-chordal-clique-partitions, ported to Lean v4.35.0-rc3 and the
module system in `C:\lean\erdos81_paper3\BKLO`). Namespace `BKLO` is kept.

| File here | Source | Changes |
|---|---|---|
| `Sampling.lean` | `BKLO/Sampling.lean` | none |
| `PartitionSampling.lean` | `BKLO/PartitionSampling.lean` | import path; `Mathlib.Algebra.Order.Ring.Pow` imported explicitly (`one_add_mul_le_pow`) |
| `BalancedParts.lean` | `BKLO/EquitablePartitionDense.lean`, lines 1–219 (up to `exists_balanced_parts`) | import paths; the §10-specific part (non-neighbourhoods) is not copied |
| `FiniteBernoulli.lean` | `BKLO/FiniteBernoulli.lean` | `Finset.prod_le_prod` → `Finset.prod_le_prod₀` (name at the pinned Mathlib) |
| `BipartiteMatching.lean` | `BKLO/BipartiteMatching.lean` | none |

## The asymptotic triangle packing library (0a)

Copied from the author's registered package `asymptotic_triangle_packing`
(github.com/jtraverso, version 2 at commit 760e503, "Haxell–Rödl transfer form for triangles").
It cannot be required as a package next to `dross`, since both declare a library with glob
`LeanPool.+`.

| File here | Source | Changes |
|---|---|---|
| `ATPLib.lean`, `ATPLib/**` (53 files) | `LeanPool/AsymptoticTrianglePacking{.lean,/**}` | import lines only (`LeanPool.AsymptoticTrianglePacking` → `BKLOT.Vendor.ATPLib`); declarations keep the namespace `LeanPool.AsymptoticTrianglePacking` |
| `ATPTransfer.lean` | `Solution.lean` | namespace `BKLOT.ATP`; import of the vendored library |
