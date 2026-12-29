# The question and earlier constructions

The uniform theorem concerns the $(v,d,d-1)$ condition. Distinct parallel coordinate hyperplanes must have zero inner product when entries at the same free coordinates are compared. At $d=3$ this compares entire square slices. It allows solutions with stronger properties.

## Where the question appears

* [González-Regadera and Falcón, *A computational framework for multidimensional loop-cocyclic Hadamard matrices*, p. 2](https://arxiv.org/pdf/2609.18380v1#page=2) define the condition for $d>2$ and state in September 2026 that “it is not currently known whether there is an improper d-dimensional Hadamard matrix of every even order.” They use “improper” for this hyperplane requirement.
* [Krčadinac, Pavčević and Tabak, *Three-dimensional Hadamard matrices of Paley type*, p. 2](https://arxiv.org/pdf/2305.12415v2#page=2) discuss the question at sides $2\bmod 4$. For dimension at least four they cite Question 12, p. 419 of Yang, Niu and Xu, *Theory and Applications of Higher-Dimensional Hadamard Matrices*, second edition (2010). The book reference here is through their paper. In [slides 5–6](https://web.math.pmf.unizg.hr/acco/conf/CSEECDMA-HigherDim.pdf#page=19), Krčadinac also singles out dimension three.
* [Álvarez, Armario, Frau and Real, *On higher dimensional cocyclic Hadamard matrices*](https://doi.org/10.1007/s00200-014-0242-3) discuss the difficulty of sides twice an odd integer. Requiring a cocyclic construction imposes an additional condition.
* [Yang (1986), pp. 86–87](https://doi.org/10.1360/csb1986-31-2-85) and the [indexed account of Yang and Hu (1988)](https://zbmath.org/0654.05015) for Zbl 0654.05015 ([bibliographic record](https://api.zbmath.org/v1/document/0654.05015)) describe earlier constructions and the implication from the ordinary Hadamard conjecture in dimensions at least four. The [matching proof](../hypercubes/Proof.md) here has no such hypothesis.

## Recent results and terms

[Krčadinac, Pavčević and Tabak, Theorems 1.2 and 2.3](https://doi.org/10.1016/j.ffa.2023.102306) give the dimension-raising operation used here and construct cubes of order $q+1$ for odd prime powers $q$. [Bahmanian and Suda, *Hadamard Hypercubes*](https://arxiv.org/abs/2605.16722) introduce the $(v,d,\ell)$ notation and derive cube constructions from conference matrices. In [*A Hadamard Cube of Order 22*](https://arxiv.org/abs/2610.01065), they give an explicit solution at that order. A proof for all even sides must cover the orders outside these families too.

The strong condition of orthogonal parallel lines in every planar section would require ordinary Hadamard matrices in those sections. At side 6, for instance, a cube in the present sense exists although a $6\times6$ Hadamard matrix cannot exist. The cube argument therefore gives no resolution of the ordinary matrix conjecture. There are also different complex-valued objects called “Hadamard cubes.”

## Ingredients used here

* [Golay, *Complementary series*](https://doi.org/10.1109/TIT.1961.1057620) supplies the language of complementary pairs. We check the three small pairs explicitly and prove the doubling and product rules.
* The four-direction construction uses Yang multiplication, following [Đoković, *Hadamard matrices from base sequences: An example*, Section 4, equation (4.2)](https://arxiv.org/abs/1002.4008). The proof in [Yang.lean](../cubes/lean/Hadamard/Yang.lean) works in integer coordinates.
* The perfect binary arrays use a sign version of Turyn composition. See [Muzychuk and Xiang, Theorem 3.3](https://arxiv.org/abs/math/0501026). The [formalization](../cubes/lean/Hadamard/Translations.lean) verifies the needed correlation calculation.
* The ordinary matrices use the Paley and Goethals–Seidel constructions. The large-order argument also uses a specialization of [Verma, *Skew and symmetric Hadamard matrices with a prescribed odd part*, Lemma 4.1 and Theorem 4.2](https://arxiv.org/abs/2612.27940). The [doubling and block-circulant argument](../cubes/lean/Hadamard/Clifford.lean) is proved here.
* The symmetric conference construction at the same order is the symmetric case of [Bahmanian and Suda, Theorem A](https://arxiv.org/abs/2605.16722). We also use a different consequence of a conference matrix of order $n+1$, namely a sign cube of side $2n$.

## Numerical inputs

[BaseSequences.lean](../cubes/lean/Hadamard/BaseSequences.lean) contains twenty examples of $BS(j+1,j)$. Each consists of four rows of signs with lengths $j+1,j+1,j,j$. Set bits are minus signs, starting at position zero. The following table gives their origins.

| $j$ | Source |
|---|---|
| 3, 5, 6, 7, 9, 11, 12, 14, 15, 21, 23 | Finite searches for pairs of rows with opposite autocorrelation sums |
| 18, 24 | [Đoković, *Classification of near-normal sequences*](https://arxiv.org/abs/0903.4390), Table 1, first representative at each length |
| 29, 30, 33, 34 | [Đoković, *On the base sequence conjecture*](https://arxiv.org/abs/1003.1454), first entries of Tables 3, 4, 7, 8 respectively |
| 36, 38 | [The same paper](https://arxiv.org/abs/1003.1454), Proposition 2.1 |
| 39 | [Đoković, *Small orders of Hadamard matrices and base sequences*](https://arxiv.org/abs/1008.2043), Section 2 |

The nine published examples were decoded from the author’s mathematical encodings. The convention for pairs of reversed positions is in [Đoković, p. 3](https://arxiv.org/pdf/1003.1454#page=3). During exploration we also consulted [a larger table of base sequences in BoundlessResearch/OpenProblems](https://github.com/BoundlessResearch/OpenProblems/blob/0429ff469f9bb50a03a0fe5f1d3ef9066f08f04a/proofs/CS-G-MM-0011.regime-small-n.lean). This distribution uses the twenty inputs described above and contains no code from that project. No general base sequence existence conjecture is assumed.

The eleven [cyclic certificates](../cubes/lean/Hadamard/Certificates) are explicit sign tables found in this project. The [independent verifier](../verification/check.py) reads their [row encodings](../construction/witnesses.json) and checks every nonzero displacement along the three relevant directions. Both the cyclic tables and all the base sequences are checked in Lean independently of how they were found.

## Scope of the literature check

The search through 29 December 2026 included arXiv, OpenAlex, Crossref, zbMATH, citation lists for the recent papers, [Krčadinac’s publications](https://web.math.pmf.unizg.hr/~krcko/radovi.html) and public GitHub results. Queries combined “Hadamard” with “three-dimensional”, “hypercubes”, “higher-dimensional”, “improper”, “all even orders”, “parallel hyperplanes” and “net cubes”. We found the explicit open-status statements above and no earlier unconditional proof of the all-even assertion for dimension three.

That search may miss recent or unindexed work. It does not establish historical priority. This is a research manuscript prepared with OpenAI Codex and accompanied by machine-checked proofs. Independent mathematical review is welcome.
