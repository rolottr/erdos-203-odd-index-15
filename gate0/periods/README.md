# Conditional union bounds for eight square periods

For each period M the verifier recomputes the complete pool of primes dividing gcd(2^M−1, 3^M−1), checks that no cofactor remains and computes the joint order d for every prime. Each prime may remove one arbitrary multiplicative fibre. Empty fibres can only weaken a cover.

The pair of images modulo 5 and 7 takes all 24 values on the 12-square. A simultaneous translation therefore puts both targets at 1. For each of the 12 targets modulo 13, let U be the 82 or 83 remaining cells of that square. The lifts of a cell to the M-square vary by the subgroup of twelfth powers, of order e = d/gcd(12,d). For any other prime, only cells with the same e-th power of the image as the target can contribute. Each compatible cell loses exactly 1/e of its lifts.

For each prime take the largest histogram count on U, divide it by e times the size of U, then sum over primes. The largest of the twelve sums is an upper bound on the **conditional** fraction covered by the remaining primes. It is below one for each of the eight periods, ruling out pure covers at those periods. The argument does not handle arbitrary periods or additional algebraic classes.

[constants.json](constants.json) records the pool size, sum of reciprocal orders and maximum conditional bound in that order. The periods are 5,040, 10,080, 15,120, 20,160, 30,240, 55,440, 60,480 and 110,880. Related results already exclude these periods. See [prior work](../../PRIOR_WORK.md).

For M = 360 the explicit targets in `verify.py` attain 79,594 hits among 129,600 cells. No optimality claim is made. As an arithmetic control, the verifier also checks a five-term rational sum used in exploratory density estimates. This check proves no asymptotic formula. The harness plants a missing prime, a smaller bound, an inflated hit count and an incorrect sum before rerunning the unmodified calculation.
