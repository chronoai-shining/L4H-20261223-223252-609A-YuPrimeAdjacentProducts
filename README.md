# Can the integers from one to any given size be ordered so that every adjacent product plus one is prime?

## Original statement

Let $a(n)$ count the permutations $(p_1,\ldots,p_n)$ of $1,\ldots,n$ such that
$$p_i p_{i+1}+1\ \text{is prime for every }1\le i<n.$$
Only consecutive entries are tested. Count a permutation and its reversal separately if they differ. Include the empty permutation when $n=0$.

Is $a(n)>0$ for every integer $n\ge0$?

At $n=5$ the order $(5,2,1,4,3)$ gives $11,3,5,13$. Testing the endpoints would give $16$, which is irrelevant to the linear condition.

## Source or original work

Ethan Yu proposed this in A397619. derekste recorded it in Formal Conjectures. In Open Math Agents, thatoneguy006 recorded the statement, gblacher2 gave a reduction, ANaka verified sizes through one hundred and i-qedaudit supplied paths for all positive sizes through five thousand. The later check by kimihiro64 addresses only a local condition in a proposed construction.

## Definitions and assumptions

The order may depend on $n$. Neither endpoint is prescribed. Sizes $0$ and $1$ have no adjacent pairs.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Permutations with each adjacent product one less than a prime

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A397/A397619.seq

Paper 6b2bac1fca2843b0b399677b / 4 / root

SHA-256: 1195b86ea33071a52a089b0151da8a6ea8c845a71463c8d40f84faf02fcb52c9

Ethan Yu, OEIS A397619, revision twenty five, lines five and six, conjecture in the fourth sentence of the comment.

%N A397619 Number of permutations p of [n] such that p(i)*p(i+1) + 1 is prime for all 1 <= i <= n-1.
%C A397619 Since reversals are counted separately, a(n) is even for n>=2. No two odd numbers can be adjacent, as odd * odd + 1 is even and greater than 2. Therefore for odd n the permutation alternates parity. Conjecture: a(n)>0 for all n. Verified up to n = 27. For n>=2, a(n) > 0 implies a prime == 1 mod n, not exceeding n^2 - n + 1.
