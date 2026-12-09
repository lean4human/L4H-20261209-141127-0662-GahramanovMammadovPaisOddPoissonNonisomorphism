-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
-- D5/S3/Geometry/Poisson/PaisPoissonNonisomorphism.lean#D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.result
import Target
import D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism

noncomputable section

namespace WishpoolPais
open Omega.PaisPoisson

private theorem span_singleton_eq {p q : PaisPolynomial} (h : p = q) :
    Ideal.span ({p} : Set PaisPolynomial) = Ideal.span {q} := by
  rw [h]

private theorem span_singleton_neg (p : PaisPolynomial) :
    Ideal.span ({p} : Set PaisPolynomial) = Ideal.span {-p} := by
  apply le_antisymm <;> rw [Ideal.span_le]
  · intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    have h : -p ∈ Ideal.span ({-p} : Set PaisPolynomial) :=
      Ideal.subset_span (Set.mem_singleton _)
    simpa only [neg_neg] using (Ideal.span ({-p} : Set PaisPolynomial)).neg_mem h
  · intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact (Ideal.span ({p} : Set PaisPolynomial)).neg_mem
      (Ideal.subset_span (Set.mem_singleton _))

private def quotientEquiv {I J : Ideal PaisPolynomial} (h : I = J) :
    (PaisPolynomial ⧸ I) ≃ₐ[ℝ] (PaisPolynomial ⧸ J) := by
  subst J
  exact AlgEquiv.refl ℝ (PaisPolynomial ⧸ I)

private theorem quotientEquiv_mk {I J : Ideal PaisPolynomial} (h : I = J)
    (p : PaisPolynomial) :
    quotientEquiv h (Ideal.Quotient.mk I p) = Ideal.Quotient.mk J p := by
  cases h
  rfl

private def coordinateEquiv (n m : ℕ) :
    PaisCoordinateAlgebra n m ≃ₐ[ℝ] Paper n m := by
  refine quotientEquiv ?_
  first
  | rfl
  | apply span_singleton_eq
    unfold paisRelation
    ring
  | refine (span_singleton_neg _).trans (span_singleton_eq ?_)
    unfold paisRelation
    ring

private def paperProjection (n m : ℕ) : PaisPolynomial →ₐ[ℝ] Paper n m :=
  Ideal.Quotient.mkₐ ℝ _

private theorem coordinateEquiv_mk (n m : ℕ) (p : PaisPolynomial) :
    coordinateEquiv n m (Ideal.Quotient.mk (paisRelationIdeal n m) p) =
      paperProjection n m p := by
  unfold coordinateEquiv paperProjection
  exact quotientEquiv_mk _ p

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

set_option maxHeartbeats 800000 in
private theorem paperBracket_eq (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Ω s : ℝ)
    (a b : PaisCoordinateAlgebra n m) :
    (paperPoisson n m hn hm (-Ω) (-s)).bracket.ham
        (coordinateEquiv n m a) (coordinateEquiv n m b) =
      coordinateEquiv n m (paisBracket n m Ω s a b) := by
  let q := paperProjection n m
  let bracket := (paperPoisson n m hn hm (-Ω) (-s)).bracket
  let X (i : Fin 4) : PaisPolynomial := MvPolynomial.X i
  let agrees (i j : Fin 4) : Prop :=
    bracket.ham (q (X i)) (q (X j)) = q (paisPolynomialBracket n m Ω s (X i) (X j))
  have table := quotientBracket_table n m hn hm (-Ω) (-s)
  have qC (r : ℝ) : q (MvPolynomial.C r) = algebraMap ℝ (Paper n m) r := q.commutes r
  have huPow : q (X 0) ^ n = q (X 0) ^ (n - 1) * q (X 0) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hvPow : q (X 1) ^ m = q (X 1) ^ (m - 1) * q (X 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hforward :
      agrees 0 1 ∧ agrees 0 2 ∧ agrees 0 3 ∧ agrees 1 2 ∧ agrees 1 3 ∧ agrees 2 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      dsimp only [agrees, X]
      first
      | refine table.uv.trans ?_
      | refine table.ux.trans ?_
      | refine table.uy.trans ?_
      | refine table.vx.trans ?_
      | refine table.vy.trans ?_
      | refine table.xy.trans ?_
      norm_num [paisPolynomialBracket, MvPolynomial.pderiv_X, Algebra.smul_def,
        qC, map_add, map_sub, map_mul, map_pow, map_neg, map_natCast, huPow, hvPow] <;> ring
  obtain ⟨huv, hux, huy, hvx, hvy, hxy⟩ := hforward
  have hdiag (i : Fin 4) : agrees i i := by
    dsimp only [agrees]
    rw [bracket.self_zero]
    simp [paisPolynomialBracket]
  have hreverse (i j : Fin 4) (h : agrees i j) : agrees j i := by
    dsimp only [agrees] at h ⊢
    rw [bracket.skew, h, ← map_neg, ← poly_skew]
  have hgen (i j : Fin 4) : agrees i j := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact hdiag _
      | assumption
      | exact hreverse _ _ huv
      | exact hreverse _ _ hux
      | exact hreverse _ _ huy
      | exact hreverse _ _ hvx
      | exact hreverse _ _ hvy
      | exact hreverse _ _ hxy
  let f := paisRepresentative n m a
  let g := paisRepresentative n m b
  have hf : Ideal.Quotient.mk (paisRelationIdeal n m) f = a :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective a)
  have hg : Ideal.Quotient.mk (paisRelationIdeal n m) g = b :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective b)
  calc
    bracket.ham (coordinateEquiv n m a) (coordinateEquiv n m b) =
        bracket.ham (q f) (q g) := by
      rw [← coordinateEquiv_mk n m f, ← coordinateEquiv_mk n m g, hf, hg]
    _ = q (paisPolynomialBracket n m Ω s f g) :=
      compare_polynomials q bracket n m Ω s hgen f g
    _ = coordinateEquiv n m (paisBracket n m Ω s a b) :=
      (coordinateEquiv_mk n m _).symm

end WishpoolPais

open Omega.PaisPoisson

theorem wishpool_solution : wishpool_target_prop := by
  intro n m hn hm Ω hΩ
  rintro ⟨e, he⟩
  apply D5.S3.Geometry.Poisson.PaisPoissonNonisomorphism.result n m hn hm (-Ω)
    (neg_ne_zero.mpr hΩ)
  let a := WishpoolPais.coordinateEquiv n m
  have hinv (p q : PaisCoordinateAlgebra n m) :
      e.symm (paisBracket n m Ω 1 p q) =
        paisBracket n m Ω (-1) (e.symm p) (e.symm q) := by
    have h := he (e.symm p) (e.symm q)
    simpa only [AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply] using
      (congrArg e.symm h).symm
  refine ⟨(a.symm.trans e.symm).trans a, ?_⟩
  intro x y
  obtain ⟨x, rfl⟩ := a.surjective x
  obtain ⟨y, rfl⟩ := a.surjective y
  have hsource (p q : PaisCoordinateAlgebra n m) :
      (paperPoisson n m hn.pos hm.pos (-Ω) (-1)).bracket.ham (a p) (a q) =
        a (paisBracket n m Ω 1 p q) :=
    WishpoolPais.paperBracket_eq n m hn.pos hm.pos Ω 1 p q
  have htarget (p q : PaisCoordinateAlgebra n m) :
      (paperPoisson n m hn.pos hm.pos (-Ω) 1).bracket.ham (a p) (a q) =
        a (paisBracket n m Ω (-1) p q) := by
    simpa only [neg_neg] using WishpoolPais.paperBracket_eq n m hn.pos hm.pos Ω (-1) p q
  change a (e.symm (a.symm ((paperPoisson n m hn.pos hm.pos (-Ω) (-1)).bracket.ham (a x) (a y)))) =
    (paperPoisson n m hn.pos hm.pos (-Ω) 1).bracket.ham
      (a (e.symm (a.symm (a x)))) (a (e.symm (a.symm (a y))))
  simpa only [hsource, htarget, AlgEquiv.symm_apply_apply] using congrArg a (hinv x y)
