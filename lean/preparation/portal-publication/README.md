# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The first ten thousand prime clusters with gaps at most ten

## Original statement

    List the primes in increasing order. For an integer gap limit $d\ge 1$, split the list at every gap strictly larger than $d$ and nowhere else. Call each resulting maximal block a cluster and count its length in primes. Number the clusters from $1$.
    
    At $d=10$, let $a(n)$ be the length of cluster $n$. For every $1\le n\le 10000$, $a(n)$ equals row $n$ of Jwalin Bhatt’s table linked in A402276. The target contains all ten thousand counts. The list starts with $30,16,1,15,4,25$.
    
    The first cluster runs from $2$ through $113$ and has length $30$. The second runs from $127$ through $199$ and has length $16$. The third consists of $211$ alone. The sixth runs from $331$ through $467$ and has length $25$.

## Source or original work

    Jwalin Bhatt supplied the sequence, the four examples and the table of ten thousand counts. His related A402275 measures the distance between the endpoints.

## Definitions and assumptions

    Use all positive primes in increasing order. A gap equal to the limit is allowed. A cluster includes both endpoints and cannot be extended on either side. The first cluster starts at two.
