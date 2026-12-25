Ancillary files for the paper

    Rainbow basis decompositions with a linear girth deficit
    Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

Lean verifies the linear girth theorem in Part F, Section 1. For some absolute positive integer $d$ and all sufficiently large $n$, take any $n$ bases of rank $n$. If $dk\le n$ and every $n-k$ distinct used parallel classes are independent, the rows can be permuted so that every column is a basis. Rows may overlap, with no bound on how often a class occurs.

FILES

    rota_linear_girth.tex and rota_linear_girth.pdf
        Standalone manuscript source and rendered paper.
    ../README.md
        Project layout, prerequisites, theorem scope and check record.
    ../scripts/
        Reproducibility scripts.
    ../RotaHighGirth/LinearGirth.lean
        linearGirthGrid and linearGirthCircuits for the main theorem.
    ../RotaHighGirth/GrowingArbitrary.lean
        arbitraryOverlapGrid and its supporting development.
    ../RotaHighGirth/Capacity.lean
        Augmentation, the general capacity theorem and cap three.
    ../RotaHighGirth/Exclusions.lean
        Exchange with exclusions for finite matroids.
    ../Audit.lean, ../lean-toolchain, ../lakefile.toml and ../lake-manifest.json
        Public declarations checked, Lean version and dependency pins.

HOW TO REPRODUCE

Install Git and elan. The pinned toolchain and Lake manifest select Lean and Mathlib. Run from the repository root.

lake exe cache get
python3 scripts/verify.py

The script builds the library, checks the axiom reports and replays the project modules in dependency order. The allowed axioms are propext, Classical.choice and Quot.sound.

Run the finite checks with Python 3.10 or later.

python3 -B scripts/check_cell_caps.py
python3 -B scripts/check_concentrated_rows.py
python3 -B scripts/check_marked_vacancies.py
python3 -B scripts/check_original_walks.py
python3 -B scripts/check_positive_omissions.py
python3 -B scripts/check_refreshing_columns.py
python3 -B scripts/check_restarting_repairs.py
python3 -B scripts/check_spread_omissions.py
python3 -B scripts/check_vacancy_flag.py

In the paper directory run pdfLaTeX three times to resolve the references. The TeX source contains its own bibliography.

cd paper
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode rota_linear_girth.tex || exit 1
done

LICENSE

The paper (TeX and PDF) is licensed under Creative Commons Attribution 4.0
International. See paper/LICENSE. The Lean code and Python checks are
licensed under the Apache License 2.0. See LICENSE in the top directory.
