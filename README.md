# Weight-one conflict matchings and recolouring in the Standard (2,2)-Conjecture

**Yiyan Zhang** · November 26, 2026

[English paper (PDF)](main.pdf) · [中文论文（PDF）](main-zh.pdf) · [Theorem-to-Lean index](FORMALIZATION.md) · [Version 1.0.2](https://github.com/Wenxin666-code/standard-2-2-conjecture-conflict-matchings/releases/tag/v1.0.2)

Give each edge of a finite simple graph a colour (red or blue) and a weight (1 or 2). An edge is a *conflict* when its ends have equal sums in its own colour.

**Theorem 1.1.** Every finite simple graph has a labelling in which all blue edges distinguish their ends, the red conflicts form a matching, and each edge of that matching has weight 1.

Baudon, Bensmail and Vayssieres asked whether the red conflicts could be made a matching. For a fixed labelling with the properties above, Proposition 2.4 gives a criterion for eliminating all conflicts by changing only the matching edges. The full Standard $(2,2)$-Conjecture remains open. [Original question, p. 135](https://www.opuscula.agh.edu.pl/vol46/2/art/opuscula_math_4606.pdf#page=9)

中文读者可从[中文论文](main-zh.pdf)开始。定理 1.1 证明所有蓝边均合格，剩余红色冲突边两两无公共端点，且权均为 1。命题 2.4 给出仅改动这些冲突边即可消除全部冲突的充要条件。

## Check the proofs

With [elan](https://github.com/leanprover/elan) installed, run this command from the repository root. The project pins Lean 4.19.0 and uses its standard library.

```sh
lake build
```

All five numbered results have corresponding Lean proofs. Theorem 1.1 and Lemma 2.2 share one explicit literature input, one direction of the Thomassen–Wu–Zhang classification. The other three results are verified under their stated hypotheses. The build audits the logical axioms used by the project theorems. [Proof index and exact scope](FORMALIZATION.md)

## Reproduce the finite check

The published run used Python 3.10.20 and NetworkX 3.4.2. In a Python environment, run:

```sh
python -m pip install -r verification/requirements.txt
python verification/check_light_recolour.py
```

The script fixes one labelling on each of the 994 connected graphs on three to seven vertices. Of these, 625 are already proper and 55 more can be repaired by changing only the conflict matching. The other 314 fixed labellings require a change outside it. The script checks the criterion against all 1,469 candidate weight assignments and asserts the reported counts.

## Build or cite the paper

The [English](main.tex) and [Chinese](main-zh.tex) LaTeX sources share a [bibliography](references.bib). With a TeX Live installation including XeLaTeX, BibTeX, latexmk, AMS classes and the CTeX/Fandol packages for Chinese, run:

```sh
latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir=build main.tex
latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir=build main-zh.tex
```

To cite the manuscript, use *Cite this repository* on GitHub or the [citation metadata](CITATION.cff). Both language editions carry the same author credit and contribution statement.
