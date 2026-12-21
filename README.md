# Turán and multicolour Ramsey bounds for suspensions of even cycles

Bernardo Quintero

[![Verify the article package](https://github.com/king-tero/even-cycle-suspension-ramsey/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/even-cycle-suspension-ramsey/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25501829.svg)](https://doi.org/10.5281/zenodo.25501829)

**DOI:** [`10.5281/zenodo.25501829`](https://doi.org/10.5281/zenodo.25501829) · **certXiv:** [certxiv:2612.00150](https://certxiv.org/abs/certxiv:2612.00150) · **Hexagon:** `hexagon:2612.05600` · **Author:** Bernardo Quintero ([ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X))

[Article](suspensions.pdf) · [Source](suspensions.tex) · [Formal statements](validation/report/statements.txt)

The suspension $\mathcal S^r F$ adds the same $r-2$ vertices to each edge of a graph $F$. How many colours are needed to avoid a monochromatic suspension when **every** $r$-set must receive a colour? For every fixed $r\ge 3$, Corollary 3 gives

$$
R_c(\mathcal S^r C_6)=\Theta(c^{3/2}),\qquad
R_c(\mathcal S^r C_{10})=\Theta(c^{5/4}).
$$

Theorem 1 constructs dense hypergraphs whose links avoid a prescribed even cycle. Theorem 2 gives the corresponding lower bounds for multicolour Ramsey numbers. For example, the bounds for $C_{14}$ are $\Omega(n^{r-1+1/8})$ edges and $\Omega(c^{8/7})$ vertices, respectively.

## The two steps

1. Use a product in a group to define an edge on labelled vertex classes. Fixing all but two vertices leaves a bipartite graph with the same edge test, after two changes of variables. This works even when the group is noncommutative.
2. Recover each vertex's position from the colour. The data that correct a sum of labels simultaneously distinguish the positions. This gives ordinary colourings of complete hypergraphs with a bound independent of the extension degree apart from the indicated power of the field size.

For the earlier extremal results see [Mukherjee](https://doi.org/10.1016/j.ejc.2024.103935) and [Liu](https://arxiv.org/abs/2608.22414v2). The stronger asymptotic formula for suspensions of $C_4$ is due to [Lazebnik and Mubayi](https://doi.org/10.1006/aama.2001.0794). The graph constructions have their own history. The appendix identifies the matrix model with components of the Lazebnik–Ustimenko graphs. Section 6 uses the [Terlep–Williford result](https://doi.org/10.1137/11085298X) as reported in [Lazebnik and Wang, Section 4.7](https://doi.org/10.37236/14054). It does not require a separate new exclusion proof.

## What is formalized

The [Lean project](lean/Suspension.lean) contains 198 named theorem targets. A copy may put the vertices of the suspended graph in any positions. In particular, the hypotheses of the final transfer do not prescribe vertex classes for a putative monochromatic copy.

| Part of the argument | Entry points in `Suspension` |
|---|---|
| Product, edge count and exclusion of ordinary copies | `Product.card_admissible_of_pos`, `Product.tupleLink_free`, `productTupleRelation_patternFree` |
| Sum transfer on all unordered edges, including the colour count | [`transfer_for_sums`](lean/Suspension/SumTheorem.lean) |
| Central subgroup, quotient and suspension colouring | [`suspension_coloring`](lean/Suspension/GroupTheorem.lean) |
| Alternating matrix products in both parity cases | `Trace.no_short_closed_group_walk_odd`, `Trace.no_short_closed_group_walk_even` |

Compare [the actual statements](validation/report/statements.txt) with Propositions 4, 6 and 7. The formal proof takes the group and graph hypotheses of Proposition 7 as inputs. The construction and identification of the particular graph families, the external cycle-exclusion result, and the asymptotic conclusions are outside that formal statement.

The [finite verifier](verify.py) tests the matrix, Wenger and Terlep–Williford models, the ordered links, the quotient and the ordinary colouring construction. It checks all 560 triples on 16 vertices, all 221,184 colour records in that example, and a separate example in which the order matters. See [the complete output](verify.log). These checks supplement the proofs.

## Reproduction

Start in the repository root with Bash, GNU coreutils and zstd. The Python verifier uses only the standard library. Run it with normal assertions enabled.

~~~bash
set -euo pipefail
sha256sum --strict -c SHA256SUMS
python3 -B verify.py | diff -u verify.log -
mkdir -p results
zstd -dc validation/suspensions.ndjson.zst > results/suspensions.ndjson
(cd results && sha256sum -c ../validation/export.sha256)
python3 -B validation/coverage.py results/suspensions.ndjson validation/targets.txt \
  | diff -u validation/report/coverage.log -
~~~

The [workflow](.github/workflows/verify.yml) runs the artifact checks on pushes and pull requests. The Lean build is available by manual dispatch. For the external kernels and negative controls, see the [replay guide](validation/README.md).

To reproduce the PDF, use pdfLaTeX with Latin Modern, AMS, geometry, booktabs, microtype and hyperref. The archived PDF used pdfTeX 1.40.28. Other installations may give different PDF bytes.

~~~bash
set -eu
export SOURCE_DATE_EPOCH=1797724800 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -file-line-error -no-shell-escape -interaction=nonstopmode -halt-on-error suspensions.tex
done
~~~

## Disclosure and license

The author used AI in the research, Lean formalization, verification and writing of this work.

[Apache License 2.0](LICENSE)
