# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can the integers from one to any given size be ordered so that every adjacent product plus one is prime?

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
