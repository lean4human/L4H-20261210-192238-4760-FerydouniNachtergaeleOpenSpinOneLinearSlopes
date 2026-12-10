# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ferydouni–Nachtergaele conjecture on the gap slopes of open spin-1 chains

## Original statement

    Ferydouni and Nachtergaele conjectured that the magnitudes of the two one-sided slopes in Eq. (6.10) grow linearly with $L$ for open boundaries. Prove the following signed asymptotic formulation.
    
    For every integer $L\ge 2$, show that $0<D_L<3^L$. For the spacing
    $$
    \zeta_1(\varepsilon,L)=\lambda_{D_L+1}(\varepsilon,L)-\lambda_{D_L}(\varepsilon,L),
    $$
    show that both one-sided slopes exist at each such $L$.
    $$
    \mu_1^\pm(L)=\lim_{\varepsilon\to 0^\pm}\frac{\zeta_1(\varepsilon,L)-\zeta_1(0,L)}{\varepsilon}.
    $$
    Show that there is a real number $a\in[1/2,1]$ for which the following two limits hold as the integer chain length $L\to\infty$.
    $$
    \frac{\mu_1^+(L)}{L}\longrightarrow -a,\qquad
    \frac{\mu_1^-(L)}{L}\longrightarrow a.
    $$
    
    Take the one-sided perturbation limits at fixed chain length first, then divide the resulting slopes by the real value of the chain length and let the chain length tend to infinity.

## Source or original work

    Robert Ferydouni and Bruno Nachtergaele, On the Spectrum of Some Temperley–Lieb Spin Chains, arXiv:2609.38074v1 (29 September 2026). DOI 10.48550/arXiv.2609.38074. §6.2.1, printed and PDF p. 33, Eq. (6.10) and the paragraph that follows. In the discussion of open boundaries, the authors write “We conjecture the magnitude of μ₁±(L) grows linearly in L.” Table 2 and Fig. 5 on pp. 33–34 give finite-size data. The perturbation is Eq. (6.9), p. 32. The open-chain bonds are fixed by §2.1, Eq. (2.5), p. 4.

## Definitions and assumptions

    Let $L\ge 2$ be an integer and consider a spin-$1$ chain on $(\mathbb{C}^3)^{\otimes L}$ with open boundaries. Let $P^{(j)}_{x,x+1}$ be the orthogonal projection onto total spin $j$ on sites $x$ and $x+1$, acting as the identity on all other sites. For a real parameter $\varepsilon$ with $|\varepsilon|<1$, set
    $$
    H_1(\varepsilon,L)=\sum_{x=1}^{L-1}\bigl(P^{(0)}_{x,x+1}-\varepsilon P^{(1)}_{x,x+1}\bigr).
    $$
    Write $D_L=\dim_{\mathbb{C}}\ker H_1(0,L)$ for the unperturbed ground-state degeneracy. Denote the eigenvalues of $H_1(\varepsilon,L)$ by $\lambda_1(\varepsilon,L)\le\cdots\le\lambda_{3^L}(\varepsilon,L)$, with multiplicity.
