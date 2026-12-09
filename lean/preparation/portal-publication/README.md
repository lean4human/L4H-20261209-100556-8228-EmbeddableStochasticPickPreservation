# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Preservation of embeddable stochastic matrices by Pick functions

## Original statement

    Let $A$ be a real square row-stochastic matrix, so its entries are nonnegative and each row sums to $1$. Call $A$ embeddable if it is nonsingular and $A=exp(B)$ for a real matrix $B$ whose off-diagonal entries are nonnegative and whose row sums are zero.
    
    Suppose that $A$ is embeddable and that its complex spectrum lies in $D=mathbb C\setminus(-\infty,0]$. For every Pick function $f$ on $D$ that is positive on $(0,\infty)$, must the matrix value $f[A]$ also be embeddable?

## Source or original work

    Charles R. Johnson, Samir Mondal, and Michael J. Tsatsomeros, Powers, Roots, and Positivity, arXiv:2609.06298v1 (5 September 2026), DOI 10.48550/arXiv.2609.06298. Conclusion, Table 2, row 13 and table note, p. 22. See §1, p. 2 for the general Pick preservation question, §2.3, Definition 2.7, Lemma 2.8 and Remark 2.9, p. 7 for the calculus, and §3.1.4, Remark 3.28, p. 17 for embeddability.

## Definitions and assumptions

    Here a Pick function is analytic on $D$ and satisfies $\operatorname{Im} f(z)\,\operatorname{Im} z\ge 0$ there. The positivity condition is $f(x)>0$ for every real $x>0$. By Lemma 2.8, the Lean target uses the representation
    $$
    f(z)=a+bz+\int_{(0,\infty)}\frac{tz-1}{t+z}\,d\mu(t),
    $$
    where $a\in\mathbb R$, $b\ge0$ and $\mu$ is a finite nonnegative Borel measure on $(0,\infty)$. For $z=i$ the kernel is $i$, so convergence there gives finite mass. The matrix value is given by Remark 2.9,
    $$
    f[A]=aI+bA+\int_{(0,\infty)}\bigl[tI-(1+t^2)(A+tI)^{-1}\bigr]\,d\mu(t).
    $$
    The spectral condition is equivalent to $\det(A+tI)\ne0$ for every real $t\ge0$.
