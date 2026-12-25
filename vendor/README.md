# Tripartite triangle decomposition in Lean

The linear girth proof uses an exact triangle decomposition, including the step from a fractional decomposition to an integral one. The `Tripartite` library in [lakefile.toml](../lakefile.toml) builds the 163 proof modules imported transitively by [BKLOT.Thm11](BKLOT/Thm11.lean), including that file. No upstream challenge files, compiled proof objects or answer stubs are included.

## Local proof libraries

The 20 [RotaRectangular](RotaRectangular) modules match the [public rectangular proof](https://github.com/cosecantai/rota-rectangular/tree/9deaba7a886a35b30d8f721fc9f2e9234f9e313a/RotaRectangular). The 20 [RotaSmallExcess](RotaSmallExcess) modules match the [public small-excess proof](https://github.com/cosecantai/rota-small-excess/tree/23c331a83871d69b6c28a6c6ea28206df4dc6fba/RotaSmallExcess) with one change. [Allocation.lean](RotaSmallExcess/Allocation.lean) imports the [identical rectangular proof](RotaRectangular/Allocation.lean) to avoid duplicate declarations. The Apache notices below apply to the third-party graph sources.

## Source and license

These sources are from Juan Pablo Traverso Gianini's repositories. Each link pins the revision used. All four copies of the [Apache 2.0 license](LICENSE) are identical. Copyright and contributor information is retained in the sources. The license here applies to these upstream files. See also the upstream [notes on the packing library](BKLOT/Vendor/README.md).

| Local files | Original revision | Role |
|---|---|---|
| `BKLOT/` (149 Lean modules) | [triangle-decompositions-tripartite](https://github.com/jtraverso/triangle-decompositions-tripartite/tree/fd5c713e00cc03454878cdfc3acd8a7c9b0c19de) | Exact decomposition via the Barber–Kühn–Lo–Osthus–Taylor transfer |
| `PartiteFractional/` (12) | [fractional-triangle-decompositions-tripartite](https://github.com/jtraverso/fractional-triangle-decompositions-tripartite/tree/d2331132eac8b9c9c1891ba14162745d567ebfdb) | Fractional decomposition bound of Allsop, Bowtell, Lesgourgues and Petrova |
| `ErdosPaperI/FiniteLPDuality.lean` | [erdos81-fractional-split-profiles](https://github.com/jtraverso/erdos81-fractional-split-profiles/tree/f8690bcba57bddc5deefd8626f5b07e0d63e6086) | Finite linear programming duality |
| `LeanPool/MaxFlowMinCut.lean` | [dross-fractional-triangle-decomposition](https://github.com/jtraverso/dross-fractional-triangle-decomposition/tree/7720b7b591e606d5a56f1d935d8be650dcbf6c6f) | Max-flow min-cut |

## Local changes

The project uses Lean and Mathlib v4.36.0. The upstream projects target v4.35.0-rc3. Two source files have local compatibility edits, identified by a comment before `module`.

- [CoreGapRegularFamily](BKLOT/Vendor/ATPLib/Internal/AX1/CoreGapRegularFamily.lean) imports `Mathlib.Combinatorics.SimpleGraph.DegreeSum` explicitly for the degree-sum identity.
- [FiniteLPDuality](ErdosPaperI/FiniteLPDuality.lean) supplies explicit arguments to `Set.exists_min_image` and proves the support and sum identities using the intersection of finite sets.

All other included Lean files match their pinned originals byte for byte. Two unused BKLOT files, `Latin.lean` and `Vendor/ATPLib/Internal/Assemble.lean`, are outside the import closure.

## Check the dependency

From the project root run `lake build BKLOT.Thm11` or build the full project with `lake build`. Building from source can take several minutes. The upstream code produces deprecation and style warnings on the newer toolchain.

[Full.lean](RotaSmallExcess/Full.lean) uses `BKLOT.cor16_ablp` at positive slack above 0.76895. The 2% case needs degree at least 0.801 times the part size, giving slack 0.03205. [Adapter.lean](RotaSmallExcess/Adapter.lean) translates the finite simple graph and its triangle partition into the three incidence relations used to complete the grid. The final theorem's transitive axiom report covers the imported proof.
