# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shapiro’s star transposition identity word count

## Original statement

    For every positive integer $e$, let $K_{1,e}$ be the star with one center and $e$ leaves. Let $c_{2e}(K_{1,e})$ count the words $(a_1,\ldots,a_{2e})$ in its edges that use every edge at least once and satisfy $\tau_{a_1}\cdots\tau_{a_{2e}}=1$. Then
    
    $$c_{2e}(K_{1,e})=\frac{(2e)!}{(e+1)!}=e!\operatorname{Cat}_e.$$

## Source or original work

    Boris Shapiro, Transposition Cayley Spectra and Subgraph Counts, version one, Section Four point One, page thirteen, Conjecture One, first part. The coefficient is defined in Section Three point One, page four.

## Definitions and assumptions

    For an edge $a=\{u,v\}$, the permutation $\tau_a=(u\ v)$ swaps its two endpoints and fixes all other vertices. The product is taken in the symmetric group on the vertices of the star. Words are ordered and the edges of the fixed star are distinct. The Catalan number is $\operatorname{Cat}_e=\binom{2e}{e}/(e+1)$.
