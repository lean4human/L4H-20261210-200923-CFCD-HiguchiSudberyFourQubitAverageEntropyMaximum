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

    A. Higuchi and A. Sudbery, “How entangled can two couples get?”, Physics Letters A 273 (2000), DOI 10.1016/S0375-9601(00)00480-1. arXiv:quant-ph/0005013v2, 15 July 2000. §3, p. 5, opening two paragraphs and displayed average. “We have not been able to solve this problem analytically.” The definition of M₄ follows on p. 5, and its value is calculated from Eq. (3.1) on p. 6.

## Definitions and assumptions

    Take $|\psi\rangle\in(\mathbb C^2)^{\otimes4}$ with $\langle\psi|\psi\rangle=1$. For $\{X,Y,Z,W\}=\{A,B,C,D\}$, write $\rho_{XY}=\operatorname{tr}_{ZW}(|\psi\rangle\langle\psi|)$ and $S(\rho)=-\sum_j\lambda_j\log_2\lambda_j$, where the eigenvalues are counted with multiplicity and $0\log_2 0=0$. Complementary pairs of a pure state have equal entropies, so the displayed three-cut average equals the average over all six pairs.
