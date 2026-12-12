-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
-- Upstream declaration D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.result.
import Target
import D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism

open Omega.PaisPoisson

-- The frozen quotient and Paper use definitionally equal relation ideals.
private theorem quot_paisRepresentative (n m : ℕ) (a : PaisCoordinateAlgebra n m) :
    quot n m (paisRepresentative n m a) = a := by
  change Ideal.Quotient.mk (paisRelationIdeal n m) (paisRepresentative n m a) = a
  unfold paisRepresentative
  exact Classical.choose_spec (Ideal.Quotient.mk_surjective (I := paisRelationIdeal n m) a)

private theorem poly_skew (n m : ℕ) (Ω s : ℝ) (f g : PaisPolynomial) :
    paisPolynomialBracket n m Ω s f g = -paisPolynomialBracket n m Ω s g f := by
  simp only [paisPolynomialBracket]
  ring

private theorem poly_add_right (n m : ℕ) (Ω s : ℝ) (f g h : PaisPolynomial) :
    paisPolynomialBracket n m Ω s f (g + h) =
      paisPolynomialBracket n m Ω s f g + paisPolynomialBracket n m Ω s f h := by
  simp only [paisPolynomialBracket, map_add]
  ring

private theorem poly_mul_right (n m : ℕ) (Ω s : ℝ) (f g h : PaisPolynomial) :
    paisPolynomialBracket n m Ω s f (g * h) =
      g * paisPolynomialBracket n m Ω s f h + h * paisPolynomialBracket n m Ω s f g := by
  simp only [paisPolynomialBracket, Derivation.leibniz, smul_eq_mul]
  ring

private theorem compare_polynomials {S : Type*} [CommRing S] [Algebra ℝ S]
    (q : PaisPolynomial →ₐ[ℝ] S) (b : SkewBiderivation S) (n m : ℕ) (Ω s : ℝ)
    (hgen : ∀ i j : Fin 4, b.ham (q (MvPolynomial.X i)) (q (MvPolynomial.X j)) =
      q (paisPolynomialBracket n m Ω s (MvPolynomial.X i) (MvPolynomial.X j)))
    (f g : PaisPolynomial) :
    b.ham (q f) (q g) = q (paisPolynomialBracket n m Ω s f g) := by
  have compareRight (p : PaisPolynomial)
      (hX : ∀ i : Fin 4, b.ham (q p) (q (MvPolynomial.X i)) =
        q (paisPolynomialBracket n m Ω s p (MvPolynomial.X i)))
      (r : PaisPolynomial) :
      b.ham (q p) (q r) = q (paisPolynomialBracket n m Ω s p r) := by
    induction r using MvPolynomial.induction_on with
    | C c =>
      have hC : q (MvPolynomial.C c) = algebraMap ℝ S c := q.commutes c
      simp [hC, paisPolynomialBracket]
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, poly_add_right, hp₁, hp₂]
    | mul_X p₁ i hp₁ =>
      simp only [poly_mul_right, map_add, map_mul, Derivation.leibniz,
        smul_eq_mul, hp₁, hX]
  apply compareRight f _ g
  intro i
  rw [b.skew, compareRight (MvPolynomial.X i) (hgen i) f, ← map_neg, ← poly_skew]

private theorem quot_C (n m : ℕ) (r : ℝ) :
    quot n m (MvPolynomial.C r) = algebraMap ℝ (Paper n m) r :=
  (quot n m).commutes r

private def paperGeneratorAgrees (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Ω s : ℝ)
    (i j : Fin 4) : Prop :=
  let q := quot n m
  let X (k : Fin 4) : PaisPolynomial := MvPolynomial.X k
  (paperPoisson n m hn hm (-Ω) (-s)).bracket.ham (q (X i)) (q (X j)) =
    q (paisPolynomialBracket n m Ω s (X i) (X j))

private theorem paperGenerator_uv (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Ω s : ℝ) :
    paperGeneratorAgrees n m hn hm Ω s 0 1 := by
  dsimp only [paperGeneratorAgrees]
  refine (quotientBracket_table n m hn hm (-Ω) (-s)).uv.trans ?_
  norm_num [paisPolynomialBracket, MvPolynomial.pderiv_X, Algebra.smul_def,
    quot_C, map_add, map_sub, map_mul, map_pow, map_neg, map_natCast]

private theorem paperGenerator_ux (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Ω s : ℝ) :
    paperGeneratorAgrees n m hn hm Ω s 0 2 := by
  dsimp only [paperGeneratorAgrees]
  refine (quotientBracket_table n m hn hm (-Ω) (-s)).ux.trans ?_
  norm_num [qy, paisPolynomialBracket, MvPolynomial.pderiv_X, Algebra.smul_def,
    quot_C, map_add, map_sub, map_mul, map_pow, map_neg, map_natCast] <;> ring

private theorem paperGenerator_uy (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Ω s : ℝ) :
    paperGeneratorAgrees n m hn hm Ω s 0 3 := by
  dsimp only [paperGeneratorAgrees]
  refine (quotientBracket_table n m hn hm (-Ω) (-s)).uy.trans ?_
  norm_num [qx, paisPolynomialBracket, MvPolynomial.pderiv_X, Algebra.smul_def,
    quot_C, map_add, map_sub, map_mul, map_pow, map_neg, map_natCast] <;> ring

private theorem paperGenerator_vx (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Ω s : ℝ) :
    paperGeneratorAgrees n m hn hm Ω s 1 2 := by
  dsimp only [paperGeneratorAgrees]
  refine (quotientBracket_table n m hn hm (-Ω) (-s)).vx.trans ?_
  norm_num [qy, paisPolynomialBracket, MvPolynomial.pderiv_X, Algebra.smul_def,
    quot_C, map_add, map_sub, map_mul, map_pow, map_neg, map_natCast] <;> ring

private theorem paperGenerator_vy (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Ω s : ℝ) :
    paperGeneratorAgrees n m hn hm Ω s 1 3 := by
  dsimp only [paperGeneratorAgrees]
  refine (quotientBracket_table n m hn hm (-Ω) (-s)).vy.trans ?_
  norm_num [qx, paisPolynomialBracket, MvPolynomial.pderiv_X, Algebra.smul_def,
    quot_C, map_add, map_sub, map_mul, map_pow, map_neg, map_natCast] <;> ring

private theorem paperGenerator_xy (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Ω s : ℝ) :
    paperGeneratorAgrees n m hn hm Ω s 2 3 := by
  have huPow : quot n m (MvPolynomial.X 0) ^ n =
      quot n m (MvPolynomial.X 0) ^ (n - 1) * quot n m (MvPolynomial.X 0) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hvPow : quot n m (MvPolynomial.X 1) ^ m =
      quot n m (MvPolynomial.X 1) ^ (m - 1) * quot n m (MvPolynomial.X 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  dsimp only [paperGeneratorAgrees]
  refine (quotientBracket_table n m hn hm (-Ω) (-s)).xy.trans ?_
  norm_num [qu, qv, paisPolynomialBracket, MvPolynomial.pderiv_X, Algebra.smul_def,
    quot_C, map_add, map_sub, map_mul, map_pow, map_neg, map_natCast, huPow, hvPow] <;> ring

set_option maxHeartbeats 1000000 in
private theorem paperGenerators_agree (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Ω s : ℝ)
    (i j : Fin 4) : paperGeneratorAgrees n m hn hm Ω s i j := by
  let bracket := (paperPoisson n m hn hm (-Ω) (-s)).bracket
  let agrees := paperGeneratorAgrees n m hn hm Ω s
  have hdiag (k : Fin 4) : agrees k k := by
    have hself :
        paisPolynomialBracket n m Ω s (MvPolynomial.X k) (MvPolynomial.X k) = 0 := by
      simp only [paisPolynomialBracket]
      ring
    dsimp only [agrees, paperGeneratorAgrees]
    rw [bracket.self_zero, hself, map_zero]
  have hreverse (k l : Fin 4) (h : agrees k l) : agrees l k := by
    dsimp only [agrees, paperGeneratorAgrees] at h ⊢
    rw [bracket.skew, h, ← map_neg, ← poly_skew]
  have huv : agrees 0 1 := paperGenerator_uv n m hn hm Ω s
  have hux : agrees 0 2 := paperGenerator_ux n m hn hm Ω s
  have huy : agrees 0 3 := paperGenerator_uy n m hn hm Ω s
  have hvx : agrees 1 2 := paperGenerator_vx n m hn hm Ω s
  have hvy : agrees 1 3 := paperGenerator_vy n m hn hm Ω s
  have hxy : agrees 2 3 := paperGenerator_xy n m hn hm Ω s
  change agrees i j
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · exact huv
  · exact hux
  · exact huy
  · exact hreverse 0 1 huv
  · exact hdiag 1
  · exact hvx
  · exact hvy
  · exact hreverse 0 2 hux
  · exact hreverse 1 2 hvx
  · exact hdiag 2
  · exact hxy
  · exact hreverse 0 3 huy
  · exact hreverse 1 3 hvy
  · exact hreverse 2 3 hxy
  · exact hdiag 3

private theorem paperBracket_eq (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Ω s : ℝ)
    (a b : PaisCoordinateAlgebra n m) :
    (paperPoisson n m hn hm (-Ω) (-s)).bracket.ham a b = paisBracket n m Ω s a b := by
  let bracket := (paperPoisson n m hn hm (-Ω) (-s)).bracket
  let f := paisRepresentative n m a
  let g := paisRepresentative n m b
  have hf : quot n m f = a := quot_paisRepresentative n m a
  have hg : quot n m g = b := quot_paisRepresentative n m b
  calc
    bracket.ham a b = bracket.ham (quot n m f) (quot n m g) := by rw [hf, hg]
    _ = quot n m (paisPolynomialBracket n m Ω s f g) :=
      compare_polynomials (quot n m) bracket n m Ω s (paperGenerators_agree n m hn hm Ω s) f g
    _ = paisBracket n m Ω s a b := rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n m hn hm Ω hΩ
  rintro ⟨e, he⟩
  apply D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.result n m hn hm (-Ω)
    (neg_ne_zero.mpr hΩ)
  -- The parameter substitution swaps the two brackets, so use the inverse witness.
  refine ⟨e.symm, ?_⟩
  change ∀ p q : PaisCoordinateAlgebra n m,
    e.symm ((paperPoisson n m hn.pos hm.pos (-Ω) (-1)).bracket.ham p q) =
      (paperPoisson n m hn.pos hm.pos (-Ω) 1).bracket.ham (e.symm p) (e.symm q)
  intro p q
  have htarget :
      (paperPoisson n m hn.pos hm.pos (-Ω) 1).bracket.ham (e.symm p) (e.symm q) =
        paisBracket n m Ω (-1) (e.symm p) (e.symm q) := by
    simpa only [neg_neg] using paperBracket_eq n m hn.pos hm.pos Ω (-1) (e.symm p) (e.symm q)
  rw [paperBracket_eq n m hn.pos hm.pos Ω 1 p q, htarget]
  have h := he (e.symm p) (e.symm q)
  simpa only [AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply] using
    (congrArg e.symm h).symm
