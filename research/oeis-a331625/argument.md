# Arbitrarily long runs of exceptional divisor counts

KoaOkano, 29 November 2026. This is a mathematical proof of Jianing Song’s conjecture. It also gives a test for an individual divisor count. The Lean submission tracks the test and the block construction separately. [Conjecture and definition](https://oeis.org/A331625) · [Left to Solve activity](https://lefttosolve.com/p/oeis-a331625)

Write the prime factors of a positive integer $n$ in descending order, with repetitions, as $w_1,\ldots,w_s$. Let $p_j$ be the $j$-th prime. The standard candidate $A(n)=\prod_{j=1}^s p_j^{w_j-1}$ has exactly $n$ divisors. Call $n$ exceptional if some smaller positive integer also has $n$ divisors.

**Theorem.** For every positive integer $h$, there are infinitely many $k$ such that $k,k+1,\ldots,k+h-1$ are all exceptional.

### A smaller integer with the same divisor count

Suppose $w_j=w_\ell=q$ with $j<\ell$ and $p_\ell>p_j^q$. Replace the exponents $q-1$ on bases $p_j,p_\ell$ by $q^2-1,0$, respectively. The two factors in the divisor count still multiply to $q^2$. The ratio of the new integer to the old one is $(p_j^q/p_\ell)^{q-1}<1$, so $n$ is exceptional.

### Forcing repeated factors in consecutive integers

Fix distinct primes $q_0,\ldots,q_{h-1}>h$. Given $M\ge2$, put $Q=(\prod_i q_i)^M$. The Chinese remainder theorem gives $0\le a<Q$ with $q_i^M\mid a+i$ for every $i$. Consider $k=a+Qt$ for $1\le t\le Q$. Each $n_i=k+i$ lies between $1$ and $2Q^2$ for large $M$. No $q_j$ with $j\ne i$ divides $n_i$, since it would divide $i-j$.

Let $J_i$ be one plus the number of prime factors of $n_i$ greater than $q_i$, counted with multiplicity. This is the first position occupied by $q_i$ in the sorted list. I claim that for any fixed positive integer $r$, we can choose $t$ so that every $J_i$ is $O_{h,r,q_0,\ldots,q_{h-1}}(M^{1/r})$.

Average over the $Q$ choices of $t$. If $P$ is a prime with $P\nmid Q$ and $P^b\le Q$, then $P^b\mid n_i$ for at most $Q/P^b+1$ choices. For $P\le Q$, let $d$ be the largest exponent with $P^d\le Q$. Since $n_i\le2Q^2<P^{2d+3}$ and $d\ge1$,

$$v_P(n_i)\le4\min(v_P(n_i),d).$$

Primes larger than $Q$ contribute at most two factors with multiplicity because $n_i<Q^3$. For the smaller primes, the $+1$ errors in the count of choices contribute at most $1$ after division by $Q$, before applying the factor $4$, since the distinct prime powers up to $Q$ are distinct integers. Consequently

$$\mathbb E(J_i)\le 3+4\left(1+\sum_{P\le Q}\frac1{P-1}\right)
\le 7+8\sum_{P\le Q}\frac1P.$$

The sums run over primes. Write $S=\sum_{P\le Q}1/P$. An ordered $r$-tuple of these primes has product at most $Q^r$. Each product occurs at most $r!$ times by unique factorization. Hence

$$S^r\le r!\sum_{m\le Q^r}\frac1m\le r!(1+r\log Q).$$

Since $\log Q=M\sum_i\log q_i$, the expected sum of the $h$ values $J_i$ has the claimed bound. Some $t$ attains at most the average, and each $J_i$ is at most that sum.

### Completing the run

Take $r=4\max_i q_i$. Chebyshev’s classical lower bound $\pi(x)\gg x/\log x$ implies $p_j\le Cj^2$ for an absolute constant $C$ and every $j\ge1$. Thus for the chosen $t$,

$$p_{J_i}^{q_i}=O(M^{2q_i/r})=O(\sqrt M)<M$$

for all sufficiently large $M$, uniformly over these $h$ positions. The last occurrence of $q_i$ has index at least $M$ because $q_i^M\mid n_i$. Its prime base is therefore greater than $M$. Applying the two-factor replacement to the first and last copies of $q_i$ proves that every $n_i$ in this block is exceptional. Finally $q_0^M\mid k$ and $k>0$, so these starting points are unbounded as $M$ grows. [Chebyshev’s prime-counting lower bound in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Chebyshev.html#Chebyshev.pi_ge)
