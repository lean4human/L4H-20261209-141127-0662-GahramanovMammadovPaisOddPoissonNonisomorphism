import Mathlib

/-- The polynomial variables `0, 1, 2, 3` represent `u, v, x, y`. -/
abbrev PaisPolynomial := MvPolynomial (Fin 4) ℝ

noncomputable def paisRelation (n m : ℕ) : PaisPolynomial :=
  MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 -
    MvPolynomial.X 0 ^ n * MvPolynomial.X 1 ^ m

noncomputable def paisRelationIdeal (n m : ℕ) : Ideal PaisPolynomial :=
  Ideal.span {paisRelation n m}

/-- The full real coordinate quotient. -/
abbrev PaisCoordinateAlgebra (n m : ℕ) := PaisPolynomial ⧸ paisRelationIdeal n m

noncomputable def paisPolynomialBracket (n m : ℕ) (Ω s : ℝ)
    (f g : PaisPolynomial) : PaisPolynomial :=
  let u : PaisPolynomial := MvPolynomial.X 0
  let v : PaisPolynomial := MvPolynomial.X 1
  let x : PaisPolynomial := MvPolynomial.X 2
  let y : PaisPolynomial := MvPolynomial.X 3
  let pair (i j : Fin 4) : PaisPolynomial :=
    MvPolynomial.pderiv i f * MvPolynomial.pderiv j g -
      MvPolynomial.pderiv j f * MvPolynomial.pderiv i g
  MvPolynomial.C Ω * (-y * pair 0 2 + x * pair 0 3) +
    MvPolynomial.C (s * Ω) * (y * pair 1 2 - x * pair 1 3) +
    MvPolynomial.C (Ω / 2) *
      (MvPolynomial.C (n : ℝ) * u ^ (n - 1) * v ^ m -
        MvPolynomial.C (s * (m : ℝ)) * u ^ n * v ^ (m - 1)) * pair 2 3

noncomputable def paisRepresentative (n m : ℕ) (a : PaisCoordinateAlgebra n m) :
    PaisPolynomial :=
  let h : ∃ p, Ideal.Quotient.mk (paisRelationIdeal n m) p = a :=
    Ideal.Quotient.mk_surjective a
  Classical.choose h

/-- The polynomial bracket annihilates the defining relation, so it descends
    to the coordinate quotient. -/
noncomputable def paisBracket (n m : ℕ) (Ω s : ℝ)
    (a b : PaisCoordinateAlgebra n m) : PaisCoordinateAlgebra n m :=
  Ideal.Quotient.mk (paisRelationIdeal n m)
    (paisPolynomialBracket n m Ω s (paisRepresentative n m a) (paisRepresentative n m b))

def paisPreservesBracket {n m : ℕ} (e : PaisCoordinateAlgebra n m ≃ₐ[ℝ] PaisCoordinateAlgebra n m)
    (source target : PaisCoordinateAlgebra n m → PaisCoordinateAlgebra n m →
      PaisCoordinateAlgebra n m) : Prop :=
  ∀ a b, e (source a b) = target (e a) (e b)

/-- Odd-resonance nonisomorphism for the two relative signs of the generator table. -/
def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ) (_hn : Odd n) (_hm : Odd m) (Ω : ℝ), Ω ≠ 0 →
    ¬ ∃ e : PaisCoordinateAlgebra n m ≃ₐ[ℝ] PaisCoordinateAlgebra n m,
      paisPreservesBracket e (paisBracket n m Ω (-1)) (paisBracket n m Ω 1)
