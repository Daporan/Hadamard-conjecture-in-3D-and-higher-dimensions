# From the theorem to the Lean files

[Paper](paper/HadamardCubes.pdf) · [Proof in Markdown](Proof.md) · [Build and replay](lean/README.md) · [Verification records](../verification/README.md)

## Read the statement before the proof

Start at [`hadamard_cube_conjecture`](lean/Hadamard/Theorem.lean#L27). The array takes three independent indices in `Fin v` and returns an integer. The conclusion requires every entry to be $1$ or $-1$ and sets out the three separate plane products. There is no assumption about matrices of order `v`.

For the converse and the generalization, read [`all_orders_and_dimensions`](lean/Hadamard/Dimensions.lean#L33) and [`half_agreements`](lean/Hadamard/Dimensions.lean#L56). A hyperplane perpendicular to coordinate `i` is parametrized by `x : Fin d → Fin v`. The expression `i.insertNth a x` inserts the fixed level `a` and leaves the other coordinates in order. The full dimension is `d + 1`. In particular, `2 ≤ d` includes cubes. The statement assumes `1 < v` because side one has no pair of distinct levels.

The second result counts agreements by the integer equality $2A=v^d$, so there is no rounding at odd orders. Its conversion from a product sum is [`sign_dot_agreements`](lean/Hadamard/Dimensions.lean#L16).

## The point where the cases meet

The main argument is short once the constructions are available. In [Classification.lean](lean/Hadamard/Classification.lean), [`every_odd`](lean/Hadamard/Classification.lean#L28) proves existence at side $2n$ with only `Odd n` as input.

* At $`n\ge1\,000\,000`$ it invokes [`large`](lean/Hadamard/Intervals.lean#L356).
* At $`n<1\,000\,000`$ it invokes [`finish`](lean/Hadamard/Small.lean#L313), combining two additive families with a verified list of remaining cases.

[`every_even`](lean/Hadamard/Classification.lean#L34) uses [`all_even_of_twice_odd`](lean/Hadamard/Basic.lean#L186) to put back the factors of two. The tensor product is [`HasCube.mul`](lean/Hadamard/Basic.lean#L167). The converse is [`even_of_cube`](lean/Hadamard/Basic.lean#L211). Raising the dimension uses [`Sections.grow_one`](lean/Hadamard/Basic.lean#L299) and [`HasCube.higher`](lean/Hadamard/Basic.lean#L335).

## Dictionary

| Manuscript | Lean | Interpretation |
|---|---|---|
| $C(s)$ | [`HasCube`](lean/Hadamard/Basic.lean#L165) | A cube on `Fin s` satisfying [`HadamardCube`](lean/Hadamard/Basic.lean#L66) |
| $M(h)$ | [`Mat`](lean/Hadamard/Frames.lean#L213) | An ordinary sign matrix on a type of cardinality $h$ |
| $P_k(t)$ | [`Perfect`](lean/Hadamard/Words.lean#L325) | A word of length $t$ in $k$ directions, written `Perfect t k` |
| $P(i,j,k)$ | [`Table`](lean/Hadamard/Tables.lean#L169) | A balanced table, with arguments written `S i k j` |
| A table of order $p$ | [`Seed`](lean/Hadamard/Multiplication.lean#L237) | A finite type of cardinality $p$ carrying a balanced table |

The word condition in Lean tests every integer weight $f$ on differences. It says

```math
\sum_{i,j}\langle A_i,A_j\rangle f(i-j)=t f(0).
```

Indicator weights select individual lags. This form makes it easy to change the index set, take a periodic sum or concatenate words in disjoint directions.

## The additive construction

The manuscript’s joining lemma uses $g=(3m)^2$ and $h=Lv$. Read the following three interfaces first. In the first one Lean writes $h=4s$, and in the second it writes $h=4t$.

| Case in Section 2 | Lean | Resulting half-order |
|---|---|---|
| General | [`join`](lean/Hadamard/Intervals.lean#L102) | $(3m)^2u+8s$ |
| Four letters | [`small`](lean/Hadamard/Quaternions.lean#L864) and [`lite`](lean/Hadamard/Quaternions.lean#L915) | $81u+8t$ |
| Eight letters | [`medium`](lean/Hadamard/Quaternions.lean#L896) | $729u+32v$ |

All three use [`realize`](lean/Hadamard/Quaternions.lean#L833). It separates the sizes of the index sets from the signs in the eight boxes.

| Sections | Where to inspect the proof |
|---|---|
| 2 | [`glue`](lean/Hadamard/Gluing.lean#L79) splits the product sums. The two shift rules give the cancellation in the mixed rectangles. |
| 3 | [`tripleGood`](lean/Hadamard/Translations.lean#L424) proves the small ternary example. [`Reversible.combine`](lean/Hadamard/Translations.lean#L329) gives the composition rule. [`Rich.succ_pow`](lean/Hadamard/Translations.lean#L443) takes it through powers of three. |
| 4 | [`arm_letters`](lean/Hadamard/Gluing.lean#L866) handles a single period. [`sample_rows`](lean/Hadamard/Quaternions.lean#L762) and [`arm_four`](lean/Hadamard/Quaternions.lean#L781) use the exchange of two arguments to allow four copies. |
| 5 | [`root_good`](lean/Hadamard/Gluing.lean#L609), [`arm_good`](lean/Hadamard/Gluing.lean#L614), [`separate`](lean/Hadamard/Gluing.lean#L621) and [`rise`](lean/Hadamard/Gluing.lean#L734) prove the orthogonality and shift properties of the boxes containing at least two $R$ indices. See [`keyFour`](lean/Hadamard/Gluing.lean#L917) for the exceptional offsets. |
| 6–7 | [`spin_skew_row`](lean/Hadamard/Quaternions.lean#L197) and [`spin_skew_col`](lean/Hadamard/Quaternions.lean#L204) give the two matrix identities. [`slab_ok`](lean/Hadamard/Quaternions.lean#L527) and [`slab_change`](lean/Hadamard/Quaternions.lean#L561) give the other shift rule and the within-box comparisons. [`close`](lean/Hadamard/Quaternions.lean#L610) assembles both parts. |

## Words, matrix orders and interval coverage

| Sections | Where to inspect the proof |
|---|---|
| 8 | [Words.lean](lean/Hadamard/Words.lean) treats the complementary pairs. [`yang`](lean/Hadamard/Yang.lean#L837) proves Yang multiplication by finite sums in integer coordinates. The paper uses Laurent polynomials to present the same cancellations. |
| 9 | [`words15000`](lean/Hadamard/LengthSets.lean#L280) and [`words500`](lean/Hadamard/LengthSets.lean#L201) prove the two finite length intervals. [`word`](lean/Hadamard/LengthSets.lean#L339) gives $t<2^{k+9}$ for every odd $k\ge9$. |
| 10 | [`Mat.field`](lean/Hadamard/Frames.lean#L228) and [`Mat.twice`](lean/Hadamard/Frames.lean#L370) handle the Paley cases. [`Mat.word`](lean/Hadamard/Circulants.lean#L228) gives the construction from four circulants. [`Mat.raise`](lean/Hadamard/Clifford.lean#L516) proves the variable power-of-two bound. |
| 11 | [`Grid.scale`](lean/Hadamard/Intervals.lean#L48) scales a full set of residues by powers of two. [`Grid.apply`](lean/Hadamard/Intervals.lean#L132) uses it to choose the two parts. [`supply`](lean/Hadamard/Intervals.lean#L189), [`span`](lean/Hadamard/Intervals.lean#L312) and [`above`](lean/Hadamard/Intervals.lean#L347) treat the unbounded range. |
| 12 | [`bases`](lean/Hadamard/BaseSequences.lean#L47) collects the twenty numerical sequences. [`queue_ok`](lean/Hadamard/MatrixOrders.lean#L215) and [`pool_ok`](lean/Hadamard/MatrixOrders.lean#L268) turn set bits into word and ordinary matrix existence proofs. |
| 13 | [`choice_top`](lean/Hadamard/Residues.lean#L51) certifies the finite residue test. [`mid9`](lean/Hadamard/Intervals.lean#L281) and [`mid27`](lean/Hadamard/Intervals.lean#L274) cover two intermediate ranges. [`large`](lean/Hadamard/Intervals.lean#L356) handles the last interval and puts them together. |
| 14 | [`narrow_ok`](lean/Hadamard/Small.lean#L76) and [`broad_ok`](lean/Hadamard/Small.lean#L97) verify the additive families. [`all_bits`](lean/Hadamard/Small.lean#L192) checks coverage after adding the exceptional list. [`gaps_ok`](lean/Hadamard/Small.lean#L249) and [`Easy.realize`](lean/Hadamard/Small.lean#L290) check and realize the exceptional cases. |

Lean needs a covering, so a half-order may qualify by multiple routes. The disjoint counts in Section 14 follow the priority order stated there and are reproduced by [check.py](../verification/check.py).

## The remaining finite cases

| Sections | Where to inspect the proof |
|---|---|
| 14 | [`Rich.words`](lean/Hadamard/Translations.lean#L467) is the substitution used at multiples of nine. |
| 15 | [`Table.cube_exists`](lean/Hadamard/Tables.lean#L364) produces a cube at twice the table size. [`gram_stamp`](lean/Hadamard/Encoding.lean#L557) computes the contribution at distinct labels. |
| 16 | [`Conference.core`](lean/Hadamard/Tables.lean#L547) and [`Conference.twice`](lean/Hadamard/Tables.lean#L582) give the normalized matrix and the doubling rule. [`field`](lean/Hadamard/Multiplication.lean#L352) and [`dyadic`](lean/Hadamard/Multiplication.lean#L342) produce tables. [`one_more`](lean/Hadamard/Multiplication.lean#L614) gives the other conference construction. |
| 17 | [Cyclic.lean](lean/Hadamard/Cyclic.lean) proves that the packed checks imply the shift identities. In the [eleven certificates](lean/Hadamard/Certificates), start with [order 21](lean/Hadamard/Certificates/N21.lean). [`full_stock`](lean/Hadamard/Stock.lean#L36) collects all nineteen orders in the paper’s set $\mathcal T$. |
| 18 | [`corr_total`](lean/Hadamard/Directions.lean#L114) sums all field-label comparisons. [`other_zero`](lean/Hadamard/Directions.lean#L612) and [`realize`](lean/Hadamard/Directions.lean#L648) reduce the construction to conditions on the blocks. |
| 19 | [`measured`](lean/Hadamard/Multiplication.lean#L61) and [`mixed`](lean/Hadamard/Multiplication.lean#L66) verify the six masks. [`tip_net`](lean/Hadamard/Encoding.lean#L647) gives the correcting terms. [`extend`](lean/Hadamard/Multiplication.lean#L172) and [`bounded`](lean/Hadamard/Multiplication.lean#L207) finish the product construction. |

The file [modules](lean/modules) lists the build order. The root [Hadamard.lean](lean/Hadamard.lean) prints the dependencies on axioms for the three main statements. The [four-dimensional proof](../hypercubes/lean/README.md) is a separate project.
