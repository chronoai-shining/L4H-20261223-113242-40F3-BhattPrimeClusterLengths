# The first ten thousand prime clusters with gaps at most ten

## Original statement

List the primes in increasing order. For an integer gap limit $d\ge 1$, split the list at every gap strictly larger than $d$ and nowhere else. Call each resulting maximal block a cluster and count its length in primes. Number the clusters from $1$.

At $d=10$, let $a(n)$ be the length of cluster $n$. For every $1\le n\le 10000$, $a(n)$ equals row $n$ of Jwalin Bhatt’s table linked in A402276. The target contains all ten thousand counts. The list starts with $30,16,1,15,4,25$.

The first cluster runs from $2$ through $113$ and has length $30$. The second runs from $127$ through $199$ and has length $16$. The third consists of $211$ alone. The sixth runs from $331$ through $467$ and has length $25$.

## Source or original work

Jwalin Bhatt supplied the sequence, the four examples and the table of ten thousand counts. His related A402275 measures the distance between the endpoints.

## Definitions and assumptions

Use all positive primes in increasing order. A gap equal to the limit is allowed. A cluster includes both endpoints and cannot be extended on either side. The first cluster starts at two.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Lengths of maximal clusters of consecutive primes with gaps at most ten

https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A402/A402276.seq

Paper 6b2b6042ca2843b0b3995f3a / 3 / root

SHA-256: 3861d97bb9f77af0a4c354b7ced0ace225f7cafa5c8c197ae9608aadf0656fc3

OEIS A402276, revision thirteen, lines two through five, nine through thirteen and thirty, the counts, linked table, examples and offset

%S A402276 30,16,1,15,4,25,6,2,15,7,16,2,7,4,4,8,6,12,9,8,6,2,9,3,4,2,9,7,1,2,8,
%T A402276 9,4,4,7,4,2,2,1,7,3,2,2,12,3,5,2,7,1,4,4,7,2,6,7,3,3,4,1,7,1,2,3,1,
%U A402276 20,2,5,1,6,7,1,5,5,3,2,3,3,1,3,3,5,4,1,8
%N A402276 Number of primes in the n-th maximal cluster of primes with consecutive gaps at most 10.
%C A402276 Whether a later cluster contains at least 30 primes remains unresolved here. The Hardy-Littlewood prime-tuples conjecture predicts later clusters containing at least 31 primes.
%C A402276 For jump limits 2, 4 and 6, the initial counts 4, 9 and 24 are provably unique maxima since every later cluster contains at most 2, 6 and 19 primes, respectively (A399821).
%C A402276 For limit 12, the initial count 30 is exceeded by the cluster 127 to 293, containing 32 primes.
%H A402276 Jwalin Bhatt, <a href="/A402276/b402276.txt">Table of n, a(n) for n = 1..10000</a>
%e A402276 The first cluster is {2, ..., 113} and contains 30 primes, so a(1) = 30.
%e A402276 The second cluster is {127, ..., 199} and contains 16 primes, so a(2) = 16.
%e A402276 The third cluster is {211}, so a(3) = 1.
%e A402276 The sixth cluster is {331, ..., 467} and contains 25 primes, so a(6) = 25.
%t A402276 s={}; p1=2; Do[p=p1; While[NextPrime[p]-p<=10, p=NextPrime[p]]; AppendTo[s, 1+PrimePi[p]-PrimePi[p1]]; p1=NextPrime[p], {i, 84}]; s
%o A402276 (Python)
%o A402276 from sympy import nextprime
%o A402276 from itertools import islice
%o A402276 def gen_A402276():
%o A402276     p, count = 2, 1
%o A402276     while True:
%o A402276         q = int(nextprime(p))
%o A402276         if q - p > 10:
%o A402276             yield count
%o A402276             count = 0
%o A402276         count += 1
%o A402276         p = q
%o A402276 print(list(islice(gen_A402276(), 84)))
%Y A402276 Cf. A399819, A399821, A401908, A401909, A402275.
%K A402276 nonn
%O A402276 1,1
