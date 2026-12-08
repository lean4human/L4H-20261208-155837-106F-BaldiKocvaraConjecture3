# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Baldi–Kočvara Conjecture 3 on polynomial SOS degree bounds from BHC conditioning

## Original statement

    Fix a tuple of real polynomial generators $g=(g_1,\ldots,g_m)$. Consider a family $f^{(\varepsilon)}$ indexed by all positive real $\varepsilon$. Suppose every $f^{(\varepsilon)}$ is nonnegative on $S(g)$, satisfies the boundary Hessian conditions (BHC), and belongs to the domain of $\operatorname{sosdeg}_g$. If $\kappa_{\mathrm{BHC}}(f^{(\varepsilon)};g)\to+\infty$ as $\varepsilon\to0^+$, must there exist a real exponent $a>0$ such that
    $$
    \operatorname{sosdeg}_g(f^{(\varepsilon)})
    = O\!\left(\kappa_{\mathrm{BHC}}(f^{(\varepsilon)};g)^a\right)
    \quad (\varepsilon\to 0^+)?
    $$
    Equivalently, can one choose $a,C,r>0$, depending on the family, so that the degree is at most $C\kappa_{\mathrm{BHC}}(f^{(\varepsilon)};g)^a$ for every $0<\varepsilon<r$?

## Source or original work

    Lorenzo Baldi and Michal Kočvara, Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming, arXiv:2612.07255v1 (4 December 2026), DOI 10.48550/arXiv.2612.07255. §2.4, p. 8, Conjecture 3. Definitions in §2.1, pp. 3–5.

## Definitions and assumptions

    The generators and the family lie in $\mathbb R[x_1,\ldots,x_n]$, and $S(g)=\{x:g_j(x)\ge0 \text{ for every }j\}$. Set $g_0=1$. The quadratic module $Q(g)$ consists of the polynomials $\sum_{j=0}^{m}\sigma_jg_j$ with each $\sigma_j$ a sum of squares. For $f\in Q(g)$, $\operatorname{sosdeg}_g(f)$ is the least integer $d\ge0$ for which such a representation has $\deg(\sigma_jg_j)\le d$ for all $j=0,\ldots,m$. In the Archimedean setting, nonnegativity and BHC imply membership in $Q(g)$ by Marshall's theorem.
    
    For a feasible zero $z$ of $f$, write $I_z=\{j:g_j(z)=0\}$. A subset $J\subseteq I_z$ is admissible if the matrix $A_J$ with columns $\nabla g_j(z)$ for $j\in J$ has full column rank and $\nabla f(z)=\sum_{j\in J}\lambda_j\nabla g_j(z)$ for coefficients $\lambda_j>0$. BHC requires that at every feasible zero some admissible $J$ has a positive definite Lagrangian Hessian on $\ker A_J^\mathsf T$. Here $L_J=f-\sum_{j\in J}\lambda_jg_j$, and $H_J=W_J^\mathsf T\nabla^2 L_J(z)W_J$ for an orthonormal basis matrix $W_J$ of that kernel.
    
    Let $Z=\{z\in S(g):f(z)=0\}$ and let $\|f\|_1$ be the sum of the absolute values of the collected monomial coefficients. With $\mathcal J_z$ the admissible subsets, the paper defines
    $$
    \begin{aligned}
    \beta_{\mathrm{BHC}}(f;g)
    &=\min\!\left(1,\min_{z\in Z}\max_{J\in\mathcal J_z}
    \min\!\left\{\sigma_{\min}(A_J),\ \frac{\min_{j\in J}\lambda_j}{\|f\|_1},\
    \frac{\lambda_{\min}(H_J)}{\|f\|_1},\ \min_{i\notin I_z}g_i(z)\right\}\right),\\
    \kappa_{\mathrm{BHC}}(f;g)&=1/\beta_{\mathrm{BHC}}(f;g).
    \end{aligned}
    $$
    An empty minimum is $+\infty$ and an empty maximum is $0$. The parameter dependence is arbitrary.
