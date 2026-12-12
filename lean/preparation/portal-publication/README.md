# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Higuchi–Sudbery maximum of the average two-qubit entropy of a four-qubit pure state

## Original statement

    Let $|\psi\rangle$ be any normalized pure state of four labelled qubits $A,B,C,D$. For each pair $XY$, let $\rho_{XY}$ be its reduced density matrix and let $S(\rho_{XY})$ be its von Neumann entropy in bits. Determine the maximum of the average entropy. In the sharp form proposed by Higuchi and Sudbery, prove that
    
    $$\frac{S(\rho_{AB})+S(\rho_{AC})+S(\rho_{AD})}{3}\le 1+\frac12\log_2 3.$$
    
    The normalized Higuchi–Sudbery state $|M_4\rangle$ below attains this value.
    
    $$|M_4\rangle=\frac{1}{\sqrt{6}}\left(|0011\rangle+|1100\rangle+\omega\bigl(|1010\rangle+|0101\rangle\bigr)+\omega^2\bigl(|1001\rangle+|0110\rangle\bigr)\right),\qquad \omega=e^{2\pi i/3}.$$

## Source or original work

    A. Higuchi and A. Sudbery, “How entangled can two couples get?”, Physics Letters A 273 (2000), DOI 10.1016/S0375-9601(00)00480-1. arXiv:quant-ph/0005013v2, 15 July 2000. Section three, page five, opening two paragraphs and the displayed average. The authors report that they could not solve the problem analytically. The candidate state is displayed on page five. Its entropy is computed immediately after equation three point one on page six.

## Definitions and assumptions

    Take $|\psi\rangle\in(\mathbb C^2)^{\otimes4}$ with $\langle\psi|\psi\rangle=1$. For $\{X,Y,Z,W\}=\{A,B,C,D\}$, write $\rho_{XY}=\operatorname{tr}_{ZW}(|\psi\rangle\langle\psi|)$ and $S(\rho)=-\sum_j\lambda_j\log_2\lambda_j$, where the eigenvalues are counted with multiplicity and $0\log_2 0=0$. Complementary pairs of a pure state have equal entropies, so the displayed three-cut average equals the average over all six pairs.

## Source attribution

Authors: A. Higuchi, A. Sudbery

Location: Section three, page five, opening two paragraphs and the displayed average. The authors report that they could not solve the problem analytically. The candidate state is displayed on page five. Its entropy is computed immediately after equation three point one on page six.

Higuchi and Sudbery posed the global maximization problem, computed the candidate value after equation three point one, proved stationarity and reported numerical evidence. The cited fixed Trureturing theorem proves the universal upper bound and exact attainment at that state.

Previous manuscript commit: `fb10bc585edf1cd70d8175e06bb94aafd5a4b578`

## 中文题名

Higuchi–Sudbery 四量子比特纯态的平均双比特约化熵最大值问题

## 中文题面

设 $|\psi\rangle$ 为四个有标号量子比特 $A,B,C,D$ 的任意归一化纯态。对每一对 $XY$，记其约化密度矩阵为 $\rho_{XY}$，其以比特为单位的冯·诺伊曼熵为 $S(\rho_{XY})$。求平均熵的最大值。按 Higuchi 和 Sudbery 给出的候选态所确定的精确形式，证明

$$\frac{S(\rho_{AB})+S(\rho_{AC})+S(\rho_{AD})}{3}\le 1+\frac12\log_2 3.$$

下面的归一化 Higuchi–Sudbery 态 $|M_4\rangle$ 达到此值。

$$|M_4\rangle=\frac{1}{\sqrt{6}}\left(|0011\rangle+|1100\rangle+\omega\bigl(|1010\rangle+|0101\rangle\bigr)+\omega^2\bigl(|1001\rangle+|0110\rangle\bigr)\right),\qquad \omega=e^{2\pi i/3}.$$

## 中文来源说明

A. Higuchi、A. Sudbery，《How entangled can two couples get?》，Physics Letters A 273（2000），DOI 10.1016/S0375-9601(00)00480-1。arXiv:quant-ph/0005013v2，2000 年 7 月 15 日。第三节第五页开头两段及其平均熵公式。作者说明未能解析求解。候选态见第五页，其熵值见第六页式三点一紧接的计算。
