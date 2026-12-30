# Lean verification of the diagonal covering bounds

[Theorem.lean](Theorem.lean) proves `Diagonal.second_order`. One absolute constant works simultaneously for every alphabet size q ≥ 2 and every shorter length 2 ≤ n < q. [Proofs.lean](Proofs.lean) prints the public statements and their kernel dependencies.

In [Asymptotics.lean](Asymptotics.lean), `K q n` denotes the minimum number of rows whose Hamming balls of radius n − 2 cover the full q-ary space of length n. Repeated rows do not change the minimum. The theorem `covers_iff` identifies coverage with two distinct agreements. Put `L x = log₂ x`, `target q = L q + L (L q) / 2` and `E = 2 − 3 L 3 / 4`.

| Statement | Content |
| --- | --- |
| `K_upper` | For q ≥ 2, the excess at length q is at most `target q + 6`. |
| `K_lower` | For q ≥ 2, the excess at length q is at least `target q − diagonalLoss`. |
| `K_shortened` | For 2 ≤ n < q, the excess at length n is at least `target q / E − shorterLoss`. |
| `strict_coefficient` | The reciprocal of E exceeds 1.2326. |

Here the excess is `K q n − q` in the real numbers. Both loss terms are independent of q and n. Their explicit values are chosen to verify the order of the error terms.

## Reproduce

With Lean and Lake 4.24.0 available, run the following commands in this directory. The first two obtain mathlib v4.24.0 and its compiled dependencies.

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Proofs.lean
```

The statements do not require numerical data from Python. The separate instance check `python diagonal.py 6 91` tests the finite construction. Reference output from `lake env lean -DwarningAsError=true Proofs.lean` (verifying all 34 modules with zero warnings and only the standard axioms `[propext, Classical.choice, Quot.sound]`) is recorded in [`Proofs.log`](Proofs.log).

## Proof map

1. [ArrayUpper](ArrayUpper.lean) constructs a middle layer of binary columns and a code with q+d rows. [Asymptotics](Asymptotics.lean) gives a sufficient d and inverts the two finite counting inequalities using real logarithms.
2. [Unions](Unions.lean) starts with the two-hit property, forms the singleton matching, proves simultaneous exposure and derives the distinctness and antichain conditions. [LayoutCount](LayoutCount.lean) counts choices with free coordinates.
3. [DiagonalCount](DiagonalCount.lean) and [DiagonalBounds](DiagonalBounds.lean) reduce the diagonal bound to a uniform packing estimate. [Packing](Packing.lean) supplies that estimate. [Theorem](Theorem.lean) uses the resulting bound for every d.
4. [NoCells](NoCells.lean), [ToAlignment](ToAlignment.lean) and [Encoding](Encoding.lean) connect the partitions to the cube of signs. [Alignment](Alignment.lean), [Centers](Centers.lean), [Selection](Selection.lean) and [SelectionReal](SelectionReal.lean) control overlap, the residual and the selected disjoint supports.
5. [Boundary](Boundary.lean) proves a product-measure antichain estimate by summing boundary contributions of centered bits. [CubeMass](CubeMass.lean) treats frozen coordinates, and [Master](Master.lean) averages the logarithmic estimate over the partitions.
6. [LogCosh](LogCosh.lean) and [FirstTilt](FirstTilt.lean) handle the linear change of measure. [SignGap](SignGap.lean), [SignMGF](SignMGF.lean), [SignSum](SignSum.lean), [SignJensen](SignJensen.lean) and [SignTilt](SignTilt.lean) handle the second. [Combine](Combine.lean), [BothTilts](BothTilts.lean) and [PressureBound](PressureBound.lean) remove both penalties and recover the integer bound.
7. [PairCount](PairCount.lean) uses finite recurrences and a mixture of fair coins to estimate the coefficients of the forbidden-pair generating function. [PairEncoding](PairEncoding.lean) counts the actual families of subsets. [ShortMatch](ShortMatch.lean), [Shortening](Shortening.lean) and [Shortened](Shortened.lean) prove the two-round estimate and extend it to every applicable shorter length.
