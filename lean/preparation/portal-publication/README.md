# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gahramanov–Mammadov odd-resonance Pais–Uhlenbeck Poisson nonisomorphism

## Original statement

    For every odd natural numbers (n,m) and every nonzero real (Omega), let
    [
    A_{n,m}=mathbb{R}[u,v,x,y]/(x^2+y^2-u^n v^m)
    ]
    be the full real coordinate algebra. Equip (A_{n,m}) with the canonical and alternative Poisson brackets whose generator tables are equations (23), (26), and (27) of the paper, with (Omega=nomega_1=momega_2). Prove that there is no real algebra equivalence
    [
    e:A_{n,m}simeq_{mathbb R	ext{-alg}}A_{n,m}
    ]
    that transports the alternative bracket to the canonical bracket.

## Source or original work

    Ilmar Gahramanov and Gulmammad Mammadov, Polynomial integrals and Poisson structures of the Pais-Uhlenbeck oscillator, arXiv:2611.17457v1 (12 November 2026), §5.3, printed p. 5.

## Definitions and assumptions

    The quotient is the full presented real algebra, so all real characters are included. The generators are (u=H_1), (v=H_2), (x=X), and (y=Y), and the defining relation is (x^2+y^2=u^n v^m) from (16). The canonical bracket is (23). The alternative bracket is (26) together with (27). The Lean target ranges over all odd (n,minmathbb N) and all (Omegainmathbb R) with (Omega
    e0). The paper asks the coprime ordered subrange (m>nge1) with (m,n) odd and (Omega>0), which follows by specialization.
