# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ferydouni–Nachtergaele conjecture on the gap slopes of open spin-1 chains

## Original statement

    Prove the conjecture of Ferydouni and Nachtergaele for the open spin-$1$ chain. For each integer $L\ge 2$, verify $0<D_L<3^L$ and define the tracked spacing
    $$
    \zeta_1(\varepsilon,L)=\lambda_{D_L+1}(\varepsilon,L)-\lambda_{D_L}(\varepsilon,L).
    $$
    Show that the two one-sided limits at fixed $L$ exist,
    $$
    \mu_1^\pm(L)=\lim_{\varepsilon\to 0^\pm}\frac{\zeta_1(\varepsilon,L)-\zeta_1(0,L)}{\varepsilon}.
    $$
    Prove that the magnitude of each slope grows linearly with chain length. Here linear growth means that for each sign $\sigma\in\{+,-\}$ there are positive real constants $c_\sigma$ and $C_\sigma$ such that, for all sufficiently large integer $L$,
    $$
    c_\sigma L\le |\mu_1^\sigma(L)|\le C_\sigma L.
    $$

## Source or original work

    Robert Ferydouni and Bruno Nachtergaele, On the Spectrum of Some Temperley–Lieb Spin Chains, arXiv:2609.38074v1 (29 September 2026). DOI 10.48550/arXiv.2609.38074. §6.2.1, printed and PDF p. 33, Eq. (6.10) and the next paragraph, lines 4–19. The authors conjecture linear growth of both one-sided slope magnitudes for open boundaries. Table 2 on p. 33 and Fig. 5 on p. 34 give finite-size data.

## Definitions and assumptions

    Let $L\ge 2$ be an integer and consider the spin-$1$ chain on $(\mathbb{C}^3)^{\otimes L}$ with open boundaries. Let $P^{(j)}_{x,x+1}$ denote the orthogonal projection onto total spin $j$ on sites $x$ and $x+1$, acting as the identity on the other sites. For real $\varepsilon$ with $|\varepsilon|<1$, set
    $$
    H_1(\varepsilon,L)=\sum_{x=1}^{L-1}\bigl(P^{(0)}_{x,x+1}-\varepsilon P^{(1)}_{x,x+1}\bigr).
    $$
    The unperturbed Hamiltonian is positive semidefinite and has ground energy zero. Write $D_L=\dim_{\mathbb{C}}\ker H_1(0,L)$ for its ground-state degeneracy. List the eigenvalues of $H_1(\varepsilon,L)$ with multiplicity in nondecreasing order as $\lambda_1(\varepsilon,L)\le\cdots\le\lambda_{3^L}(\varepsilon,L)$.

## Source attribution

Authors: Robert Ferydouni, Bruno Nachtergaele

Location: §6.2.1, printed and PDF p. 33, Eq. (6.10) and the next paragraph, lines 4–19. In the open-boundary discussion the authors write, “We conjecture the magnitude of $\mu_1^\pm(L)$ grows linearly in $L$.” Table 2 (p. 33) and Fig. 5 (p. 34) give finite-size evidence.

Robert Ferydouni and Bruno Nachtergaele posed the conjecture about both absolute slopes and reported finite-size data. At revision 5f1bb01d92f79c036c93b564d2a7931573620ef4, Trureturing proves the stronger signed limits $\mu_1^+(L)/L\to-a$ and $\mu_1^-(L)/L\to a$ with a common $a\in[1/2,1]$. This implies both linear-growth bounds.

Previous manuscript commit: `812c886eb63f0bb0e2a3d6308fefdb9693b9710b`

## 中文题面

证明 Ferydouni 与 Nachtergaele 关于开边界自旋 $1$ 链的猜想。对每个整数 $L\ge 2$，验证 $0<D_L<3^L$，并定义所跟踪的能级间距
$$
\zeta_1(\varepsilon,L)=\lambda_{D_L+1}(\varepsilon,L)-\lambda_{D_L}(\varepsilon,L).
$$
证明固定 $L$ 时，以下两个单侧极限均存在。
$$
\mu_1^\pm(L)=\lim_{\varepsilon\to 0^\pm}\frac{\zeta_1(\varepsilon,L)-\zeta_1(0,L)}{\varepsilon}.
$$
证明两侧斜率的绝对值各自随链长线性增长。这里的线性增长指对每个符号 $\sigma\in\{+,-\}$，都存在正实数 $c_\sigma$ 和 $C_\sigma$，使得对所有充分大的整数 $L$，
$$
c_\sigma L\le |\mu_1^\sigma(L)|\le C_\sigma L.
$$

## 中文假设

设 $L\ge 2$ 为整数，考虑态空间为 $(\mathbb{C}^3)^{\otimes L}$ 的开边界自旋 $1$ 链。令 $P^{(j)}_{x,x+1}$ 为格点 $x$ 与 $x+1$ 上总自旋 $j$ 子空间的正交投影，在其余格点上取恒等算子。对满足 $|\varepsilon|<1$ 的实参数 $\varepsilon$，令
$$
H_1(\varepsilon,L)=\sum_{x=1}^{L-1}\bigl(P^{(0)}_{x,x+1}-\varepsilon P^{(1)}_{x,x+1}\bigr).
$$
未扰动的哈密顿量为半正定，基态能量为零。记其基态简并度为 $D_L=\dim_{\mathbb{C}}\ker H_1(0,L)$。将 $H_1(\varepsilon,L)$ 的特征值按非降序记为 $\lambda_1(\varepsilon,L)\le\cdots\le\lambda_{3^L}(\varepsilon,L)$，每个特征值按重数计入。

## 中文来源说明

Robert Ferydouni 与 Bruno Nachtergaele，On the Spectrum of Some Temperley–Lieb Spin Chains，arXiv:2609.38074v1（2026 年 9 月 29 日），DOI 10.48550/arXiv.2609.38074。 第 6.2.1 节，印刷与 PDF 第 33 页式 (6.10) 及其后段落（第 4–19 行）。作者猜想开边界链两侧斜率的绝对值都随链长线性增长。第 33 页表 2 和第 34 页图 5 给出有限链长数据。

## Mathematical value

Linear growth of $|\mu_1^\pm(L)|$ quantifies the size of the initial one-sided response of the tracked level spacing as the open spin-$1$ chain gets longer.

## 中文价值说明

两侧斜率绝对值 $|\mu_1^\pm(L)|$ 的线性增长刻画了开边界自旋 $1$ 链变长时，所跟踪能级间距对零扰动两侧的初始响应幅度。
