# Rainbow basis decompositions with a linear girth deficit

**Sidhartha Mani and Pranjal Mittal** · Coresource AI, Inc.

[Paper](paper/rota_linear_girth.pdf) · [TeX source](paper/rota_linear_girth.tex) · [Verification](#status)

When every $n-k$ distinct parallel classes are independent, can the deficit $k$ grow proportionally to the rank? Yes. The proof gives an absolute positive fraction for all sufficiently large ranks, without restricting how often classes recur.

## How the construction works

With every row equal to the same basis, no label is omitted. Cyclically shifting row $i$ by $i$ positions gives a square. The general argument distinguishes arrays concentrated on a few frequent labels from those where every set of $n$ labels misses many entries. Parts A–D build the tools for Parts E and F. Part G gives a separate rank-loss criterion.

## Related work

Lin treats overlapping inputs with paving simplification or paving dual. Here the girth may fall below the rank by a fixed positive fraction. The fraction and starting rank are existential. See [Lin, Rainbow decompositions of disjoint bases in split matroids and repeated bases in paving matroids](https://hexagonmath.org/pdf/2612.01857v1).

## Formal statement

The main declaration in [LinearGirth.lean](RotaHighGirth/LinearGirth.lean) uses a positive denominator $d$ for the fraction $a=1/d$. In `G j i`, the first index is the column and the second is the row.

~~~lean
theorem linearGirthGrid :
    ∃ d N₀ : ℕ, 0 < d ∧ ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ, d*k ≤ n →
    ∀ {E : Type u} [DecidableEq E] (M : Matroid E) (B : Fin n → Finset E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ S : Finset E, S ⊆ univ.biUnion B → S.card = n-k →
      Set.InjOn (fun e => M.closure {e}) S → M.Indep S) →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j)))
~~~

The complete statement and proof live in the linked file. [Audit.lean](Audit.lean) checks the exported declarations.

[LinearGirth.lean](RotaHighGirth/LinearGirth.lean) proves the theorem in two forms. The circuit formulation is `linearGirthCircuits`. The exact-size formulation is `linearGirthGrid`. In [ELabels.lean](RotaHighGirth/ELabels.lean), one input basis supplies enough additional classes to extend a smaller dependent set to size $n-k$. The injectivity condition on singleton closures means that the chosen representatives belong to distinct classes.

[EMain.lean](RotaHighGirth/EMain.lean) reduces the input to a finite set of representatives and lifts the grid back to the original rows. If every set of at most $n$ classes misses at least $100\lfloor n/10^{28}\rfloor n$ occurrences, Lean uses the spread argument. Otherwise the omissions are at most $n^2/10^{25}$ and the concentrated argument applies. [LinearGirth.lean](RotaHighGirth/LinearGirth.lean) supplies both proofs required by `ESpread.Interfaces`. The exported theorem has no such premise.

## Spread inputs

[ESpreadScale.lean](RotaHighGirth/ESpreadScale.lean) builds an initial grid with simultaneous omission and mixing bounds. [EPrescription.lean](RotaHighGirth/EPrescription.lean) reserves cells while leaving enough labels for later exchanges. [ESuitable.lean](RotaHighGirth/ESuitable.lean) counts the usable choices of helper columns. [EInstallation.lean](RotaHighGirth/EInstallation.lean) places the reserved entries and eliminates repeats. [ESpreadExecute.lean](RotaHighGirth/ESpreadExecute.lean) handles simultaneous proposals, [ESpreadShort.lean](RotaHighGirth/ESpreadShort.lean) proves the short repair and [ERepair.lean](RotaHighGirth/ERepair.lean) proves termination.

Lean uses deterministic selection, list colouring and a split based on pairs of distant rows. The manuscript uses probabilistic arguments for these steps. The formal proof establishes the main theorem independently at the fixed spread threshold above. It does not certify every intermediate estimate in the prose or a practical value of the threshold rank.

## Concentrated inputs

[FMain.lean](RotaHighGirth/FMain.lean) proves `concentratedLinearGrid` with arbitrary overlaps. The proof reduces to finitely many labels, orders the rows, and invokes [exceptional permutations](RotaHighGirth/FArrange.lean) and [fixed-entry search](RotaHighGirth/FSearch.lean). [Row recovery](RotaHighGirth/FRecovery.lean) preserves all exceptional entries.

## Supporting results

[GrowingShortfall.lean](RotaHighGirth/GrowingShortfall.lean) verifies the shortfall bound of Part F, Section 3.3 from the rank comparison, the vacancy counts and the label incidence hypotheses.

[GrowingCrossing.lean](RotaHighGirth/GrowingCrossing.lean) proves the conditional termination argument for Part F, Sections 4–6. Given the failed-search data in `FailedRound`, the union of the unreached labels provides the obstruction. Doubling the regular-row error pays for the rank correction at intersections. The construction and search are supplied by [FArrange.lean](RotaHighGirth/FArrange.lean) and [FSearch.lean](RotaHighGirth/FSearch.lean).

[GrowingEveryRow.lean](RotaHighGirth/GrowingEveryRow.lean) proves `RotaHighGirth.Growing.noExceptionalGrid`. For sufficiently large ranks, no girth condition is needed if every row has at most $n/200$ entries outside classes appearing in at least $n-\lfloor n/101\rfloor$ rows. Another sufficient condition is a common set of at most $n$ parallel classes with at most $n/20200$ entries outside it in every row. [GrowingMarkedRegular.lean](RotaHighGirth/GrowingMarkedRegular.lean) applies Part B to infrequent entries, then fills the remaining cells by the checked triangle decomposition theorem.

[LossTheorem.lean](RotaHighGirth/LossTheorem.lean) proves `RotaHighGirth.Growing.Loss.uniformRankLossGrid`. For all sufficiently large $n$ and $1\le k$ with $10^6 k^2\le n$, take $n$ disjoint bases of rank $n$ on indexed occurrences. If each set of $n$ occurrences in their union has rank at least $n-k$, the rows can be permuted to make every column a basis. Distinct occurrences may be parallel. [LossCopies.lean](RotaHighGirth/LossCopies.lean) proves `overlapRankLossGrid` directly for overlapping bases. Each selected occurrence has a row and a label. Its set contributes its full cardinality to the test, while the rank is taken on the label image. [LossFinite.lean](RotaHighGirth/LossFinite.lean) proves the explicit version in Section 7 with $n\ge10^{20}$ and $n\ge10^{15}k^2$ in `finiteOverlapRankLossGrid`. The sufficient threshold in `rankLossGrid` is $\log n\ge\exp(2\cdot10^8)$. The proof minimizes a weighted sum of total rank deficit, spent clearance and the number of columns ever reshuffled.

[LossFrozen.lean](RotaHighGirth/LossFrozen.lean) proves `RotaHighGirth.Growing.Loss.frozenColumns` for disjoint occurrence rows, $1\le k$, $10^6 k^2\le n$ and rank at least $n-k$ on each set of $n$ occurrences. Each column receives an independent set of at most $3k$ entries, at most one per row, without reusing occurrences. Each row keeps at least 98% of its entries free. For $\tau=\min(1,(\log n)/k)/100$ and $a=\tau n/10^5$, any proper flat containing a fixed column misses at least $90000an$ free entries. [LossArray.lean](RotaHighGirth/LossArray.lean) proves `RotaHighGirth.Growing.Loss.initialGrid` from the same hypotheses and the coarse threshold $\log n \ge 10^{20}$. It fills the remaining positions by row permutations and proves clearance and supply simultaneously for this initial grid. [LossRisk.lean](RotaHighGirth/LossRisk.lean) derives the necessary numerical bounds. The initial columns may still be dependent. [LossImprove.lean](RotaHighGirth/LossImprove.lean) proves the existence of improving paths. [LossTheorem.lean](RotaHighGirth/LossTheorem.lean) combines these paths with reshuffling and proves termination with every column independent.

[LossDraw.lean](RotaHighGirth/LossDraw.lean) verifies the adaptive rank test in Part G, Section 3. For any fixed starting flat of rank $n-b$, `obstructionBound` bounds the number of draw sequences whose entries all but $s$ lie in some larger closed set with bounded product of draw weights. The closed set may depend on the draws. [LossSample.lean](RotaHighGirth/LossSample.lean) proves the independent sampling estimate. [LossInterval.lean](RotaHighGirth/LossInterval.lean) proves equation (4), and [LossClearance.lean](RotaHighGirth/LossClearance.lean) bounds the failure probability per test by $n^2\exp(-900a)$.

[LossSimultaneous.lean](RotaHighGirth/LossSimultaneous.lean) proves simultaneous clearance for a finite family of tests sharing the same row permutations. Each test examines a column with one distinguished row excluded. The theorem assumes the finite size and rank bounds, at least $9000am$ omissions among the tested pools for every relevant flat and total failure bound below one. The initial array satisfies these conditions. [LossRefresh.lean](RotaHighGirth/LossRefresh.lean) applies the tests to restricted pools in each reshuffle.

[LossInitialSupply.lean](RotaHighGirth/LossInitialSupply.lean) proves that the same permutations can also ensure the initial supply bounds for every group and every flat, under the stated finite risk inequality. [LossSupply.lean](RotaHighGirth/LossSupply.lean) bounds the exponential moment by swapping two positions in one row, and [LossCode.lean](RotaHighGirth/LossCode.lean) encodes each flat on the finite pools by a basis of its intersection with them.

[LossImprove.lean](RotaHighGirth/LossImprove.lean) proves `improvingPath`. From any deficient starting column, a path through distinct columns avoids all unavailable destinations and ends with a swap that preserves or increases the target rank. This assumes the free-row sizes and closure clearance of a fresh array, with at most $b$ unavailable columns. [LossDepth.lean](RotaHighGirth/LossDepth.lean) supplies the length budget for a sufficiently large rank. [LossApply.lean](RotaHighGirth/LossApply.lean) implements a path with row-preserving permutations. [LossDecrease.lean](RotaHighGirth/LossDecrease.lean) proves that either a path or a reshuffle strictly lowers the integer potential.

The initial reservation uses disjoint occurrence rows, $1\le k$, $36k\le n$ and the rank condition on sets of size $n$. It marks at most $k$ cells in each row and column. A closed set containing the marks of one column and missing at most $n^2/(4(k+1))$ occurrences must contain the entire ground set.

## Marked placement, capacity and exchange

[MarkedBases.lean](RotaHighGirth/MarkedBases.lean) proves `RotaHighGirth.Marked.markedBases`. Given $m$ bases of any common finite rank, mark at most $k$ occurrences per input row. If $m \ge 1$ and $15k \le m$, all occurrences partition into $m$ bases. Each receives at most one mark per input row and at most $2k-1$ marks in total when $k \ge 1$. Input bases may overlap. In a square this separates $\lfloor n/15\rfloor$ prescribed entries per row. The other entries may still share a destination with an entry from the same row.

[Capacity.lean](RotaHighGirth/Capacity.lean) proves the Part C bound for every positive cap $c$ when $\lfloor(r-1)/c\rfloor+\lfloor(2r-1)/c\rfloor\le m$. The theorem `RotaRectangular.Capacity.capThree` applies to every square, including overlapping input bases. Each output basis takes at most three occurrences per input row. Every row meets at least $\lceil n/3\rceil$ output bases and every output basis meets at least that many rows. Rota's conjecture asks for a cap of one.

[Exclusions.lean](RotaHighGirth/Exclusions.lean) proves `RotaHighGirth.Exclusions.exchangeAllowed` for two bases of a finite matroid when the forbidden entries include their common elements and have rank below the rank of the matroid. It gives a nonempty exchange within the allowed sets that preserves both bases.

## Status

Lean verifies the linear girth theorem in Part F, Section 1. For some absolute positive integer $d$ and all sufficiently large $n$, take any $n$ bases of rank $n$. If $dk\le n$ and every $n-k$ distinct used parallel classes are independent, the rows can be permuted so that every column is a basis. Rows may overlap, with no bound on how often a class occurs.

Lean 4.36.0 checked the main theorem. The audit checked 901 declarations and replayed 488 modules in the kernel. All nine numerical diagnostics passed. Independent mathematical review is pending.

## Layout

The [paper directory](paper/) contains the standalone source, PDF and [ancillary guide](paper/README.txt). The [scripts directory](scripts/) contains the reproducibility tools. See the [vendored sources and attribution](vendor/README.md) for third-party proof libraries.

## Building

Install Git and elan. The pinned toolchain and Lake manifest select Lean and Mathlib. Run from the repository root.

~~~sh
lake exe cache get
python3 scripts/verify.py
~~~

The script builds the library, checks the axiom reports and replays the project modules in dependency order. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

Run the finite checks with Python 3.10 or later.

~~~sh
python3 -B scripts/check_cell_caps.py
python3 -B scripts/check_concentrated_rows.py
python3 -B scripts/check_marked_vacancies.py
python3 -B scripts/check_original_walks.py
python3 -B scripts/check_positive_omissions.py
python3 -B scripts/check_refreshing_columns.py
python3 -B scripts/check_restarting_repairs.py
python3 -B scripts/check_spread_omissions.py
python3 -B scripts/check_vacancy_flag.py
~~~

In the paper directory run pdfLaTeX three times to resolve the references. The TeX source contains its own bibliography.

~~~sh
cd paper
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode rota_linear_girth.tex || exit 1
done
~~~

## License

The [Apache License 2.0](LICENSE) covers the Lean code and Python checks. See the [vendored sources and attribution](vendor/README.md) for third-party proof libraries.

The authors license the paper (TeX and PDF) under the [Creative Commons Attribution 4.0 International License](https://creativecommons.org/licenses/by/4.0/). See [paper/LICENSE](paper/LICENSE).
