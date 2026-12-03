import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R4
import Mathlib

/-! Finite multiquadratic construction. Adapted from @ValyKay, PR 164266,
and @rautej1's residue-degree proof in R1.H2.R1.H1.R1. The ramification
argument uses the action of inertia on the individual square roots. -/
/- Residue degrees in a multiquadratic Galois extension of the rationals
divide two, including primes ramified in that extension. -/
namespace OMA.SawinLocal
open NumberField
open scoped NumberField

theorem exponent_two_of_quadratic_generators {A K : Type*} [Field A] [Field K] [Algebra A K]
    (s : Set K) (gen : Algebra.adjoin A s = ⊤)
    (quadratic : ∀ x ∈ s, ∃ b : A, x^2=algebraMap A K b) (σ : K ≃ₐ[A] K) : σ^2=1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  intro x hx
  obtain ⟨b,hb⟩ := quadratic x hx
  have h2 : (σ x)^2=x^2 := by rw [← map_pow,hb,σ.commutes]
  change σ (σ x) = x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
  · rw [h,h]
  · rw [h,map_neg,h,neg_neg]

theorem inertia_dvd_exponent {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    {n : ℕ} (expo : ∀ σ : Gal(M/ℚ), σ^n=1)
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : P.inertiaDeg ℤ ∣ n := by
  classical
  let pI : Ideal ℤ := Ideal.span {(p:ℤ)}
  have ip : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let : pI.IsPrime := (Ideal.span_singleton_prime ip.ne_zero).mpr ip
  have nonzero : pI ≠ ⊥ := by simp [pI,hp.ne_zero]
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal nonzero
  let : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R:=ℤ) P (by
    change (P.under ℤ).IsMaximal
    rw [← Ideal.over_def P pI]
    infer_instance)
  let := Ring.HasFiniteQuotients.finiteQuotient nonzero
  let := Ring.HasFiniteQuotients.finiteQuotient <|
    Ideal.ne_bot_of_mem_primesOver nonzero (Ideal.primesOver.mk pI P).2
  let := Fintype.ofFinite (ℤ ⧸ pI)
  let := Fintype.ofFinite (𝓞 M ⧸ P)
  let := Ideal.Quotient.field pI
  let := Ideal.Quotient.field P
  let : MulSemiringAction Gal(M/ℚ) (𝓞 M) := IsIntegralClosure.MulSemiringAction ℤ ℚ M (𝓞 M)
  have := IsGaloisGroup.of_isFractionRing Gal(M/ℚ) ℤ (𝓞 M) ℚ M
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ pI) (𝓞 M ⧸ P)
  obtain ⟨τ,hτ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(M/ℚ) pI P frob
  have localExp : τ^n=1 := Subtype.ext (expo τ.1)
  have lifted : frob^n=1 := by rw [← hτ,← map_pow,localExp,map_one]
  have deg := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ℤ ⧸ pI) (𝓞 M ⧸ P)
  rw [Ideal.inertiaDeg_eq_of_isMaximal pI P,← deg]
  exact orderOf_dvd_of_pow_eq_one lifted

open Polynomial in
theorem galois_of_quadratic_generators {M : Type*} [Field M] [NumberField M]
    (s : Set M) (gen : Algebra.adjoin ℚ s = ⊤)
    (quadratic : ∀ x ∈ s, ∃ b : ℚ, x^2=algebraMap ℚ M b) : IsGalois ℚ M := by
  refine isGalois_iff.mpr ⟨inferInstance,normal_iff.mpr fun z => ⟨.of_finite _ _,?_⟩⟩
  apply IntermediateField.splits_of_mem_adjoin (F:=ℚ) (K:=M) (L:=M) (S:=s) (x:=z)
  · intro x hx
    obtain ⟨b,hb⟩ := quadratic x hx
    let f : ℚ[X] := X^2-C b
    have factor : f.map (algebraMap ℚ M) = (X-C x)*(X-C (-x)) := by
      simp only [f,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,← hb,map_pow,map_neg]
      ring
    have root : aeval x f=0 := by simp [f,hb]
    have div := Polynomial.map_dvd (algebraMap ℚ M) (minpoly.dvd ℚ x root)
    rw [factor] at div
    exact ⟨.of_finite _ _,((Splits.X_sub_C x).mul (Splits.X_sub_C (-x))).of_dvd
      (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) div⟩
  · rw [IntermediateField.adjoin_eq_top_of_algebra (F:=ℚ) (S:=s) gen]
    trivial

theorem multiquadratic_inertia_le_two {M : Type*} [Field M] [NumberField M]
    (s : Set M) (gen : Algebra.adjoin ℚ s = ⊤)
    (quadratic : ∀ x ∈ s, ∃ b : ℚ, x^2=algebraMap ℚ M b)
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : P.inertiaDeg ℤ ≤ 2 := by
  have := galois_of_quadratic_generators s gen quadratic
  exact Nat.le_of_dvd (by decide)
    (inertia_dvd_exponent (exponent_two_of_quadratic_generators s gen quadratic) hp P)

theorem radical_generated_inertia {M : Type*} [Field M] [NumberField M]
    {T : List ℕ} (r : {q : ℕ // q ∈ T} → M) (sq : ∀ q, (r q)^2=(q.val : M))
    (gen : Algebra.adjoin ℚ (Set.range r)=⊤)
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : P.inertiaDeg ℤ ≤ 2 := by
  apply multiquadratic_inertia_le_two (Set.range r) gen _ hp P
  rintro x ⟨q,rfl⟩
  exact ⟨q.val,by simpa using sq q⟩

end OMA.SawinLocal

/-!
Ramification away from a list of quadratic generators.
An inertia automorphism can only change signs. A sign change forces the
underlying odd prime to divide the radicand.
-/

namespace SawinUniform
open NumberField Polynomial
open scoped NumberField

theorem unramified_radicals {M : Type} [Field M] [NumberField M]
    {T : List ℕ} (r : {q : ℕ // q ∈ T} → M)
    (sq : ∀ q, (r q)^2 = (q.val : M))
    (gen : Algebra.adjoin ℚ (Set.range r) = ⊤)
    {p : ℕ} (hp : p.Prime) (odd : 2 < p) (coprime : ∀ q ∈ T, ¬ p ∣ q)
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    P.ramificationIdx ℤ = 1 := by
  classical
  let : IsGalois ℚ M := OMA.SawinLocal.galois_of_quadratic_generators
    (Set.range r) gen (by
      rintro x ⟨q,rfl⟩
      exact ⟨q.val, by simpa using sq q⟩)
  let pI := Ideal.span {(p : ℤ)}
  have ip : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let : pI.IsPrime := (Ideal.span_singleton_prime ip.ne_zero).mpr ip
  have nz : pI ≠ ⊥ := by simp [pI, hp.ne_zero]
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal nz
  let := Ring.HasFiniteQuotients.finiteQuotient nz
  let : Finite pI.ResidueField := Finite.of_surjective
    (algebraMap (ℤ ⧸ pI) pI.ResidueField) (by
      intro z
      obtain ⟨x,rfl⟩ := Ideal.algebraMap_residueField_surjective pI z
      exact ⟨algebraMap ℤ (ℤ ⧸ pI) x, (IsScalarTower.algebraMap_apply ℤ (ℤ ⧸ pI) _ x).symm⟩)
  let : MulSemiringAction Gal(M/ℚ) (𝓞 M) :=
    IsIntegralClosure.MulSemiringAction ℤ ℚ M (𝓞 M)
  let := IsGaloisGroup.of_isFractionRing Gal(M/ℚ) ℤ (𝓞 M) ℚ M
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx pI P Gal(M/ℚ),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/ℚ)) pI P]
  refine Nat.card_eq_one_iff_exists.mpr ⟨1, fun σ => Subtype.ext ?_⟩
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  rintro x ⟨q,rfl⟩
  change σ.val (r q) = r q
  have hs : (σ.val (r q))^2 = (r q)^2 := by rw [← map_pow, sq, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  have hi : IsIntegral ℤ (r q) := by
    refine ⟨(X^2 - C (q.val : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [sq]
  let y : 𝓞 M := ⟨r q, hi⟩
  have hy : y^2 = (q.val : 𝓞 M) := by ext; exact sq q
  have neg : σ.val • y = -y := by
    apply Subtype.ext
    exact (algebraMap_galRestrict_apply ℤ σ.val y).trans h
  have hm : σ.val • y - y ∈ P := σ.property y
  rw [neg] at hm
  have hm' := P.mul_mem_left (-y) hm
  rw [show -y * (-y - y) = 2 * y^2 by ring, hy] at hm'
  have hd : ((2 * q.val : ℕ) : ℤ) ∈ pI :=
    (Ideal.mem_of_liesOver P pI _).mpr (by simpa using hm')
  have dvd := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hd)
  exact False.elim (coprime _ q.property ((hp.dvd_mul.mp dvd).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) odd)))

end SawinUniform

/-! A new prime gives a genuine quadratic step. Its square root would force
ramification of index at least two, contradicting the previous layer. -/
namespace SawinDegree
open NumberField Polynomial
open scoped NumberField

theorem sqrt_forces_ramification {K : Type} [Field K] [NumberField K]
    {q : ℕ} (hq : q.Prime) {x : K} (hx : x^2 = q) :
    ∃ P ∈ (Ideal.span {(q:ℤ)}).primesOver (𝓞 K), 2 ≤ P.ramificationIdx ℤ := by
  let I := Ideal.span {(q:ℤ)}
  have ip : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  let : I.IsPrime := (Ideal.span_singleton_prime ip.ne_zero).mpr ip
  have nz : I ≠ ⊥ := by simp [I, hq.ne_zero]
  let : I.IsMaximal := (inferInstance : I.IsPrime).isMaximal nz
  obtain ⟨P,hm,hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) I
  let : P.IsPrime := hm.isPrime
  refine ⟨P,⟨inferInstance,hl⟩,?_⟩
  have hi : IsIntegral ℤ x := by
    refine ⟨(X^2 - C (q : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hx]
  let y : 𝓞 K := ⟨x,hi⟩
  have hy : y^2 = (q : 𝓞 K) := by ext; exact hx
  have hmem : y^2 ∈ P := by
    rw [hy]
    simpa using (Ideal.mem_of_liesOver P I (q:ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  have hyP : y ∈ P := (inferInstance : P.IsPrime).mem_of_pow_mem 2 hmem
  have hmap : I.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot nz
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity I P hmap]
  have hn : ¬ IsUnit P := by
    rw [Ideal.isUnit_iff]
    exact (inferInstance : P.IsPrime).ne_top
  apply (FiniteMultiplicity.of_not_isUnit hn hmap).pow_dvd_iff_le_multiplicity.mp
  rw [Ideal.dvd_iff_le]
  unfold I
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  simpa [hy] using (Ideal.pow_mem_pow hyP 2)

end SawinDegree
namespace OMA.SawinH1

open NumberField Polynomial
open scoped NumberField

private def HasField (L : List ℕ) (D : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K)
    (r : {q : ℕ // q ∈ L} → K),
    (∀ q, (r q) ^ 2 = (q.val : K)) ∧
    Algebra.adjoin ℚ (Set.range r) = ⊤ ∧
    Module.finrank ℚ K = 2^L.length ∧
    (discr K).natAbs ^ 2 ≤ D ^ Module.finrank ℚ K ∧
    ∀ p : ℕ, p.Prime → ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.ramificationIdx ℤ ≤ if p = 2 ∨ p ∈ L then 2 else 1

private lemma adjoin_of_not_fixed {F K : Type*} [Field F] [Field K] [Algebra F K]
    (deg : Module.finrank F K = 2) (σ : K ≃ₐ[F] K)
    (x : K) (hx : σ x ≠ x) : Algebra.adjoin F {x} = ⊤ := by
  have hprime : (Module.finrank F K).Prime := by rw [deg]; decide
  apply ((Subalgebra.isSimpleOrder_of_finrank_prime F K hprime).eq_bot_or_eq_top
    (Algebra.adjoin F {x})).resolve_left
  intro h
  have hmem : x ∈ Algebra.adjoin F ({x} : Set K) := Algebra.subset_adjoin (by simp)
  rw [h] at hmem
  obtain ⟨y, rfl⟩ := Algebra.mem_bot.mp hmem
  exact hx (σ.commutes y)

private lemma derivative_mem_int {K : Type*} [Field K] [NumberField K]
    (x : 𝓞 K) (primitive : Algebra.adjoin ℚ {(x : K)} = ⊤)
    (f : ℤ[X]) (ann : aeval x f = 0) :
    aeval x (derivative f) ∈ differentIdeal ℤ (𝓞 K) := by
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K x primitive
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) ann
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ h

private lemma derivative_mem {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    (x : 𝓞 K) (primitive : Algebra.adjoin F {(x : K)} = ⊤)
    (f : (𝓞 F)[X]) (ann : aeval x f = 0) :
    aeval x (derivative f) ∈ differentIdeal (𝓞 F) (𝓞 K) := by
  have h := aeval_derivative_mem_differentIdeal (𝓞 F) F K x primitive
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) ann
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ h

private lemma not_sq_three_rat : ∀ x : ℚ, x ^ 2 ≠ (3 : ℚ) + 0 * x := by
  intro x hx
  have hsq : IsSquare ((3 : ℕ) : ℚ) := ⟨x, by rw [← pow_two, Nat.cast_ofNat]; linear_combination -hx⟩
  rw [Rat.isSquare_natCast_iff] at hsq
  exact (by decide : Nat.Prime 3).not_isSquare hsq

private lemma totallyReal_quadraticAlgebra (K : Type) [Field K] [IsTotallyReal K] (q : ℕ)
    [Fact (∀ x : K, x ^ 2 ≠ (q : K) + 0 * x)] :
    IsTotallyReal (QuadraticAlgebra K (q : K) 0) := by
  refine IsTotallyReal.mk fun w => InfinitePlace.isReal_iff.mpr ?_
  rw [NumberField.ComplexEmbedding.isReal_iff]
  let φ := InfinitePlace.embedding w
  let φK : K →+* ℂ := φ.comp (algebraMap K (QuadraticAlgebra K (q : K) 0))
  have hK : ∀ t : K, starRingEnd ℂ (φ (algebraMap K (QuadraticAlgebra K (q : K) 0) t)) =
      φ (algebraMap K (QuadraticAlgebra K (q : K) 0) t) := fun t => by
    have hr := NumberField.ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal φK)
    exact RingHom.congr_fun hr t
  let c : ℂ := φ QuadraticAlgebra.omega
  have hc2 : c ^ 2 = (q : ℂ) := by
    have hω : (QuadraticAlgebra.omega : QuadraticAlgebra K (q : K) 0) ^ 2 =
        algebraMap K (QuadraticAlgebra K (q : K) 0) (q : K) := by
      simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simpa [c, map_pow, map_natCast] using congrArg φ hω
  have hc_im : c.im = 0 := by
    have hre : c.re * c.re - c.im * c.im = (q : ℝ) := by
      simpa [sq, Complex.mul_re] using congrArg Complex.re hc2
    have him : c.re * c.im + c.im * c.re = 0 := by
      simpa [sq, Complex.mul_im] using congrArg Complex.im hc2
    have him2 : c.re = 0 ∨ c.im = 0 := mul_eq_zero.mp (by linarith)
    rcases him2 with hre0 | him0
    · have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hcim2 : c.im * c.im = 0 := by nlinarith [mul_self_nonneg c.im]
      exact mul_self_eq_zero.mp hcim2
    · exact him0
  have hconj_c : starRingEnd ℂ c = c := Complex.conj_eq_iff_im.mpr hc_im
  refine RingHom.ext fun z => ?_
  change starRingEnd ℂ (φ z) = φ z
  rcases z with ⟨x, y⟩
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
  simp only [map_add, map_mul, hK, show starRingEnd ℂ (φ QuadraticAlgebra.omega) =
    φ QuadraticAlgebra.omega from hconj_c]

private lemma two_le_ramificationIdx_of_mem_sq {M : Type} [Field M] [NumberField M]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (hmem : (p : 𝓞 M) ∈ P ^ 2) :
    2 ≤ P.ramificationIdx ℤ := by
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp0 : (p : 𝓞 M) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmap : pI.map (algebraMap ℤ (𝓞 M)) = Ideal.span {(p : 𝓞 M)} := by
    simp [pI, Ideal.map_span]
  have hpI : pI.map (algebraMap ℤ (𝓞 M)) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    exact hp0
  have hP0 : P ≠ ⊥ := by
    intro hbot
    rw [hbot, ← Ideal.zero_eq_bot, zero_pow (by decide), Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
    exact hp0 hmem
  have hdvd : P ^ 2 ∣ pI.map (algebraMap ℤ (𝓞 M)) := by
    rw [Ideal.dvd_iff_le, hmap]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have hem := pow_dvd_iff_le_emultiplicity.mp hdvd
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime hP0 inferInstance).irreducible hpI,
    normalize_eq, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count pI P hpI] at hem
  exact Nat.cast_le.mp hem

private lemma ramificationIdx_le_two_int {L : Type} [Field L] [NumberField L]
    (hdeg : Module.finrank ℚ L = 2)
    (p : Ideal ℤ) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx ℤ ≤ 2 := by
  classical
  letI : Fintype (p.primesOver (𝓞 L)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)
  rw [← IsFractionRing.finrank_eq ℤ ℚ (𝓞 L) L, hdeg] at hsum
  let Q : p.primesOver (𝓞 L) := Ideal.primesOver.mk p P
  have hle1 : P.ramificationIdx ℤ ≤ P.ramificationIdx ℤ * P.inertiaDeg ℤ :=
    Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos P ℤ)
  have hle2 : Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ ≤
      ∑ q : p.primesOver (𝓞 L), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
    Finset.single_le_sum (f := fun q : p.primesOver (𝓞 L) =>
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
  exact hle1.trans (hle2.trans hsum.le)

private lemma ramificationIdx_le_two_tower {F L : Type} [Field F] [Field L]
    [NumberField F] [NumberField L] [Algebra F L] (hdeg : Module.finrank F L = 2)
    (p : Ideal (𝓞 F)) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx (𝓞 F) ≤ 2 := by
  classical
  letI : Fintype (p.primesOver (𝓞 L)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L, hdeg] at hsum
  let Q : p.primesOver (𝓞 L) := Ideal.primesOver.mk p P
  have hle1 : P.ramificationIdx (𝓞 F) ≤ P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) :=
    Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos P (𝓞 F))
  have hle2 : Q.1.ramificationIdx (𝓞 F) * Q.1.inertiaDeg (𝓞 F) ≤
      ∑ q : p.primesOver (𝓞 L), q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) :=
    Finset.single_le_sum (f := fun q : p.primesOver (𝓞 L) =>
      q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
  exact hle1.trans (hle2.trans hsum.le)

private lemma hasField_base : HasField [3] 12 := by
  classical
  haveI : Fact (∀ x : ℚ, x ^ 2 ≠ (3 : ℚ) + 0 * x) := ⟨not_sq_three_rat⟩
  let K₁ := QuadraticAlgebra ℚ (3 : ℚ) 0
  letI : Field K₁ := inferInstanceAs (Field (QuadraticAlgebra ℚ (3 : ℚ) 0))
  letI : NumberField K₁ := NumberField.of_module_finite ℚ K₁
  letI : IsTotallyReal K₁ := totallyReal_quadraticAlgebra ℚ 3
  have hdeg : Module.finrank ℚ K₁ = 2 := QuadraticAlgebra.finrank_eq_two (3 : ℚ) 0
  let ω : K₁ := QuadraticAlgebra.omega
  have hω : ω ^ 2 = (3 : K₁) := by
    change (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (3 : ℚ) 0) ^ 2 = 3
    simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  let r : {q : ℕ // q ∈ ([3] : List ℕ)} → K₁ := fun _ => ω
  have hr : ∀ q, (r q) ^ 2 = (q.val : K₁) := by
    intro q
    have hq3 : q.val = 3 := by simpa using q.2
    rw [hq3]
    exact hω
  have hgenω : Algebra.adjoin ℚ ({ω} : Set K₁) = ⊤ := by
    apply top_unique
    rintro ⟨x, y⟩ _
    rw [QuadraticAlgebra.mk_eq_add_smul_omega]
    exact (Algebra.adjoin ℚ ({ω} : Set K₁)).add_mem
      ((Algebra.adjoin ℚ ({ω} : Set K₁)).algebraMap_mem _)
      ((Algebra.adjoin ℚ ({ω} : Set K₁)).smul_mem
        (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  have hgen : Algebra.adjoin ℚ (Set.range r) = ⊤ := by
    have hrange : Set.range r = ({ω} : Set K₁) := by
      ext z
      simp [r]
    rw [hrange]
    exact hgenω
  have hω_int : IsIntegral ℤ ω := by
    refine ⟨(X ^ 2 - C 3 : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hω]
  let ω_int : 𝓞 K₁ := ⟨ω, hω_int⟩
  have hω_int_sq : ω_int ^ 2 = (3 : 𝓞 K₁) := Subtype.ext hω
  have hder : 2 * ω_int ∈ differentIdeal ℤ (𝓞 K₁) := by
    have h := derivative_mem_int ω_int hgenω (X ^ 2 - C 3) (by simp [hω_int_sq, map_ofNat])
    simpa [derivative_pow, map_ofNat] using h
  have hdvd : (differentIdeal ℤ (𝓞 K₁)).absNorm ∣ (Ideal.span {2 * ω_int}).absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hder)
  have hsq : (discr K₁).natAbs ^ 2 ≤ 12 ^ Module.finrank ℚ K₁ := by
    have hdvd2 := pow_dvd_pow_of_dvd hdvd 2
    have h12 : (2 * ω_int) ^ 2 = ((12 : ℕ) : 𝓞 K₁) := by
      calc (2 * ω_int) ^ 2 = 4 * ω_int ^ 2 := by ring
      _ = 4 * (3 : 𝓞 K₁) := by rw [hω_int_sq]
      _ = ((12 : ℕ) : 𝓞 K₁) := by rw [Nat.cast_ofNat]; norm_num
    have hnorm_sq : (Ideal.span {2 * ω_int}).absNorm ^ 2 = 12 ^ Module.finrank ℚ K₁ := by
      rw [← map_pow, Ideal.span_singleton_pow, h12, Ideal.absNorm_span_natCast,
        ← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K₁) K₁]
    rw [hnorm_sq, NumberField.absNorm_differentIdeal K₁ (𝓞 K₁)] at hdvd2
    exact Nat.le_of_dvd (pow_pos (by decide) _) hdvd2
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, r, hr, hgen, hdeg, hsq, ?_⟩
  intro p hp P hP
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  split_ifs with hcond
  · have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpInt.ne_zero).mpr hpInt
    exact ramificationIdx_le_two_int hdeg (Ideal.span {(p : ℤ)}) P
  · have hp2 : p ≠ 2 := fun h => hcond (Or.inl h)
    have hp3 : p ≠ 3 := fun h => hcond (Or.inr (by simp [h]))
    have hnotmem : 2 * ω_int ∉ P := by
      intro hmem
      have h12P : ((12 : ℤ) : 𝓞 K₁) ∈ P := by
        have h12eq : ((12 : ℤ) : 𝓞 K₁) = (2 * ω_int) ^ 2 := by
          calc ((12 : ℤ) : 𝓞 K₁) = 4 * (3 : 𝓞 K₁) := by norm_num
          _ = 4 * ω_int ^ 2 := by rw [hω_int_sq]
          _ = (2 * ω_int) ^ 2 := by ring
        rw [h12eq, pow_two]
        exact P.mul_mem_left _ hmem
      have hcomap : (12 : ℤ) ∈ P.under ℤ := h12P
      rw [← Ideal.over_def P (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hcomap
      have hpdvd : p ∣ 12 := Int.ofNat_dvd.mp hcomap
      have : p = 2 ∨ p = 3 := by
        have hp_le : p ≤ 12 := Nat.le_of_dvd (by decide) hpdvd
        interval_cases p <;> simp_all <;> contradiction
      rcases this with rfl | rfl <;> contradiction
    have hndvd : ¬ P ∣ differentIdeal ℤ (𝓞 K₁) := by
      intro hd
      exact hnotmem ((Ideal.dvd_iff_le.mp hd) hder)
    have hunram : Algebra.IsUnramifiedAt ℤ P := not_dvd_differentIdeal_iff.mp hndvd
    exact le_of_eq (Ideal.ramificationIdx_eq_one P ℤ)

private lemma hasField_cons {L : List ℕ} {D q : ℕ}
    (h3 : 3 ∈ L) (hq : q.Prime) (hq2 : q ≠ 2) (hqL : q ∉ L)
    (h : HasField L D) : HasField (q :: L) (D * q) := by
  classical
  rcases h with ⟨K, _, _, _, r, hr, hgen, degree, hD, hram⟩
  by_cases hsq : ∃ x : K, x ^ 2 = (q : K)
  · rcases hsq with ⟨x, hx⟩
    obtain ⟨P,hP,ge⟩ := SawinDegree.sqrt_forces_ramification hq hx
    have le := hram q hq P hP
    rw [if_neg (not_or.mpr ⟨hq2,hqL⟩)] at le
    omega
  · haveI : Fact (∀ x : K, x ^ 2 ≠ (q : K) + 0 * x) :=
      ⟨by simpa only [zero_mul, add_zero] using fun x hx => hsq ⟨x, hx⟩⟩
    let K' := QuadraticAlgebra K (q : K) 0
    letI : Field K' := inferInstanceAs (Field (QuadraticAlgebra K (q : K) 0))
    letI : NumberField K' := NumberField.of_module_finite K K'
    letI : IsTotallyReal K' := totallyReal_quadraticAlgebra K q
    have hdeg : Module.finrank K K' = 2 := QuadraticAlgebra.finrank_eq_two (q : K) 0
    let ω : K' := QuadraticAlgebra.omega
    have hω : ω ^ 2 = (q : K') := by
      change (QuadraticAlgebra.omega : QuadraticAlgebra K (q : K) 0) ^ 2 = (q : K')
      simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    have hqK'_ne : (q : K') ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hω_ne : ω ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide)] at hω
      exact hqK'_ne hω.symm
    let σ : K' ≃ₐ[K] K' :=
      { toFun := star
        invFun := star
        left_inv := star_involutive
        right_inv := star_involutive
        map_mul' := fun x y => by rw [star_mul, mul_comm]
        map_add' := star_add
        commutes' := fun t => by
          change star (⟨t, 0⟩ : QuadraticAlgebra K (q : K) 0) = ⟨t, 0⟩
          simp }
    have hσω : σ ω = -ω := by
      change star (QuadraticAlgebra.omega : QuadraticAlgebra K (q : K) 0) =
        -QuadraticAlgebra.omega
      apply QuadraticAlgebra.ext <;> simp
    let r' : {n : ℕ // n ∈ q :: L} → K' := fun n =>
      if hn : n.val = q then ω
      else algebraMap K K' (r ⟨n.val, (List.mem_cons.mp n.2).resolve_left hn⟩)
    have hr' : ∀ n, (r' n) ^ 2 = (n.val : K') := by
      intro n
      by_cases hn : n.val = q
      · simp only [r', dif_pos hn, hn, hω]
      · simp only [r', dif_neg hn, ← map_pow, hr, map_natCast]
    have hgen' : Algebra.adjoin ℚ (Set.range r') = ⊤ := by
      have hω_mem : ω ∈ Algebra.adjoin ℚ (Set.range r') := by
        have hreq : r' ⟨q, List.mem_cons_self⟩ = ω := dif_pos rfl
        exact hreq ▸ Algebra.subset_adjoin ⟨⟨q, List.mem_cons_self⟩, rfl⟩
      have hK_mem : ∀ z : K, algebraMap K K' z ∈ Algebra.adjoin ℚ (Set.range r') := by
        let S' : Subalgebra ℚ K :=
          (Algebra.adjoin ℚ (Set.range r')).comap (IsScalarTower.toAlgHom ℚ K K')
        have hsub : Algebra.adjoin ℚ (Set.range r) ≤ S' := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨p, rfl⟩
          change algebraMap K K' (r p) ∈ Algebra.adjoin ℚ (Set.range r')
          have hpne : p.val ≠ q := fun he => hqL (he ▸ p.2)
          have hreq : r' ⟨p.val, List.mem_cons_of_mem q p.2⟩ = algebraMap K K' (r p) := by
            simp only [r', dif_neg hpne]
          exact hreq ▸ Algebra.subset_adjoin ⟨⟨p.val, List.mem_cons_of_mem q p.2⟩, rfl⟩
        rw [hgen] at hsub
        intro z
        exact hsub trivial
      refine top_unique fun z _ => ?_
      rcases z with ⟨x, y⟩
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
      exact Subalgebra.add_mem _ (hK_mem x) (Subalgebra.mul_mem _ (hK_mem y) hω_mem)
    have hω_int_prop : IsIntegral ℤ ω := by
      refine ⟨(X ^ 2 - C (q : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
      simp [hω]
    let ω_int : 𝓞 K' := ⟨ω, hω_int_prop⟩
    have hω_int_sq : ω_int ^ 2 = (q : 𝓞 K') := Subtype.ext hω
    have hω_diff : ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
      have hmod : q % 4 = 1 ∨ q % 4 = 3 := by
        have := hq.eq_two_or_odd
        omega
      rcases hmod with hq1 | hq3
      · let k : ℕ := q / 4
        have hk : q = 4 * k + 1 := by omega
        let u : K' := (1 + ω) / 2
        have hu : u ^ 2 = u + (k : K') := by
          have hqK : (q : K') = 4 * (k : K') + 1 := by exact_mod_cast hk
          dsimp [u]
          linear_combination (hω + hqK) / 4
        have hu_int_prop : IsIntegral ℤ u := by
          refine ⟨(X ^ 2 - (X + C (k : ℤ)) : ℤ[X]), ?_, ?_⟩
          · refine monic_X_pow_sub ?_
            exact (degree_add_le _ _).trans_lt (max_lt (by simp) (degree_C_le.trans_lt (by norm_num)))
          · simp [hu]
        let u_int : 𝓞 K' := ⟨u, hu_int_prop⟩
        have hu_int_sq : u_int ^ 2 = u_int + (k : 𝓞 K') := Subtype.ext hu
        have hu_prim : Algebra.adjoin K {(u_int : K')} = ⊤ := by
          apply adjoin_of_not_fixed hdeg σ
          intro he
          apply hω_ne
          have he' : σ u = u := he
          dsimp [u] at he'
          simp only [map_div₀, map_add, map_one, hσω, map_ofNat] at he'
          linear_combination -he'
        have hder := derivative_mem (F := K) (K := K') u_int hu_prim
          (X ^ 2 - X - C (k : 𝓞 K)) (by simp [hu_int_sq])
        have hder' : 2 * u_int - 1 ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          simpa [derivative_pow, map_ofNat] using hder
        have hωeq : 2 * u_int - 1 = ω_int := by
          apply RingOfIntegers.ext
          simp only [map_sub, map_mul, map_ofNat, map_one]
          change 2 * u - 1 = ω
          dsimp [u]
          ring
        rwa [hωeq] at hder'
      · let k : ℕ := (3 * q) / 4
        have hk : 3 * q = 4 * k + 1 := by omega
        have hω_prim : Algebra.adjoin K {(ω_int : K')} = ⊤ := by
          apply adjoin_of_not_fixed hdeg σ
          intro he
          apply hω_ne
          have he' : σ ω = ω := he
          rw [hσω] at he'
          linear_combination -he' / 2
        have hderω : 2 * ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have h := derivative_mem (F := K) (K := K') ω_int hω_prim
            (X ^ 2 - C (q : 𝓞 K)) (by simp [hω_int_sq])
          simpa [derivative_pow, map_ofNat] using h
        let a : K := r ⟨3, h3⟩
        have ha : a ^ 2 = (3 : K) := hr ⟨3, h3⟩
        let t : K' := algebraMap K K' a
        have ht : t ^ 2 = (3 : K') := by
          simpa only [t, map_pow, map_ofNat] using congrArg (algebraMap K K') ha
        have ht_ne : t ≠ 0 := by
          intro hz
          rw [hz] at ht
          norm_num at ht
        have ht_int_prop : IsIntegral ℤ t := by
          refine ⟨(X ^ 2 - C 3 : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
          simp [ht]
        let t_int : 𝓞 K' := ⟨t, ht_int_prop⟩
        have ht_int_sq : t_int ^ 2 = (3 : 𝓞 K') := Subtype.ext ht
        let u : K' := (1 + t * ω) / 2
        have htw2 : (t * ω) ^ 2 = 4 * (k : K') + 1 := by
          have h3q : (3 : K') * (q : K') = 4 * (k : K') + 1 := by exact_mod_cast hk
          calc (t * ω) ^ 2 = t ^ 2 * ω ^ 2 := by ring
          _ = 3 * (q : K') := by rw [ht, hω]
          _ = 4 * (k : K') + 1 := h3q
        have hu : u ^ 2 = u + (k : K') := by
          dsimp [u]
          linear_combination htw2 / 4
        have hu_int_prop : IsIntegral ℤ u := by
          refine ⟨(X ^ 2 - (X + C (k : ℤ)) : ℤ[X]), ?_, ?_⟩
          · refine monic_X_pow_sub ?_
            exact (degree_add_le _ _).trans_lt (max_lt (by simp) (degree_C_le.trans_lt (by norm_num)))
          · simp [hu]
        let u_int : 𝓞 K' := ⟨u, hu_int_prop⟩
        have hu_int_sq : u_int ^ 2 = u_int + (k : 𝓞 K') := Subtype.ext hu
        have hu_prim : Algebra.adjoin K {(u_int : K')} = ⊤ := by
          apply adjoin_of_not_fixed hdeg σ
          intro he
          apply mul_ne_zero ht_ne hω_ne
          have he' : σ u = u := he
          dsimp [u, t] at he' ⊢
          simp only [map_div₀, map_add, map_one, map_mul, hσω, AlgEquiv.commutes, map_ofNat] at he'
          linear_combination -he'
        have hderu : 2 * u_int - 1 ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have h := derivative_mem (F := K) (K := K') u_int hu_prim
            (X ^ 2 - X - C (k : 𝓞 K)) (by simp [hu_int_sq])
          simpa [derivative_pow, map_ofNat] using h
        have htw_mem : t_int * ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have heq : 2 * u_int - 1 = t_int * ω_int := by
            apply RingOfIntegers.ext
            simp only [map_sub, map_mul, map_ofNat, map_one]
            change 2 * u - 1 = t * ω
            dsimp [u]
            ring
          rwa [heq] at hderu
        have h3ω : 3 * ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have hmul := (differentIdeal (𝓞 K) (𝓞 K')).mul_mem_left t_int htw_mem
          have heq : t_int * (t_int * ω_int) = 3 * ω_int := by
            calc t_int * (t_int * ω_int) = t_int ^ 2 * ω_int := by ring
            _ = 3 * ω_int := by rw [ht_int_sq]
          rwa [heq] at hmul
        have heq1 : 3 * ω_int - 2 * ω_int = ω_int := by ring
        rw [← heq1]
        exact (differentIdeal (𝓞 K) (𝓞 K')).sub_mem h3ω hderω
    have hdiff_bound : (differentIdeal (𝓞 K) (𝓞 K')).absNorm ^ 2 ≤ q ^ Module.finrank ℚ K' := by
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hω_diff)
      have hdvd2 := pow_dvd_pow_of_dvd hdvd 2
      have hnorm_sq : (Ideal.span {ω_int}).absNorm ^ 2 = q ^ Module.finrank ℚ K' := by
        rw [← map_pow, Ideal.span_singleton_pow, hω_int_sq, Ideal.absNorm_span_natCast,
          ← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K') K']
      rw [hnorm_sq] at hdvd2
      exact Nat.le_of_dvd (pow_pos hq.pos _) hdvd2
    have hD' : (discr K').natAbs ^ 2 ≤ (D * q) ^ Module.finrank ℚ K' := by
      have hdisc := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) K' (𝓞 K')
      have hfin : Module.finrank ℚ K' = 2 * Module.finrank ℚ K := by
        rw [← Module.finrank_mul_finrank ℚ K K', hdeg, mul_comm]
      calc (discr K').natAbs ^ 2
          = (differentIdeal (𝓞 K) (𝓞 K')).absNorm ^ 2 * ((discr K).natAbs ^ 2) ^ 2 := by
            rw [hdisc, hdeg]; ring
      _ ≤ q ^ Module.finrank ℚ K' * (D ^ Module.finrank ℚ K) ^ 2 :=
            Nat.mul_le_mul hdiff_bound (Nat.pow_le_pow_left hD 2)
      _ = q ^ (2 * Module.finrank ℚ K) * D ^ (2 * Module.finrank ℚ K) := by
            rw [hfin, ← pow_mul, mul_comm (Module.finrank ℚ K) 2]
      _ = (D * q) ^ (2 * Module.finrank ℚ K) := by
            rw [mul_pow, mul_comm (q ^ _)]
      _ = (D * q) ^ Module.finrank ℚ K' := by rw [hfin]
    have degree' : Module.finrank ℚ K' = 2^(q :: L).length := by
      rw [← Module.finrank_mul_finrank ℚ K K', hdeg, degree, List.length_cons, pow_succ]
    refine ⟨K', inferInstance, inferInstance, inferInstance, r', hr', hgen', degree', hD', ?_⟩
    intro p hp P' hP'
    letI : P'.IsPrime := hP'.1
    letI : P'.LiesOver (Ideal.span {(p : ℤ)}) := hP'.2
    let P := P'.under (𝓞 K)
    letI : P.LiesOver (Ideal.span {(p : ℤ)}) :=
      Ideal.LiesOver.tower_bot P' P (Ideal.span {(p : ℤ)})
    haveI : P.IsPrime := Ideal.isPrime_of_liesOver P' P
    have hP_bound := hram p hp P ⟨inferInstance, inferInstance⟩
    have htower := Ideal.ramificationIdx_tower (R := ℤ) P P'
    by_cases hpq : p = q
    · have hpq2 : ¬ (p = 2 ∨ p ∈ L) := by
        rw [hpq]
        exact not_or.mpr ⟨hq2, hqL⟩
      rw [if_neg hpq2] at hP_bound
      have hloc : P'.ramificationIdx (𝓞 K) ≤ 2 :=
        ramificationIdx_le_two_tower hdeg P P'
      have hcond : p = 2 ∨ p ∈ q :: L := Or.inr (hpq ▸ List.mem_cons_self)
      rw [if_pos hcond, htower]
      nlinarith
    · have hnotmem : ω_int ∉ P' := by
        intro hmem
        have hqP : ((q : ℤ) : 𝓞 K') ∈ P' := by
          have hqeq : ((q : ℤ) : 𝓞 K') = ω_int ^ 2 := by
            simpa using hω_int_sq.symm
          rw [hqeq, pow_two]
          exact P'.mul_mem_left _ hmem
        have hcomap : (q : ℤ) ∈ P'.under ℤ := hqP
        rw [← Ideal.over_def P' (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hcomap
        have hpdvd : p ∣ q := Int.ofNat_dvd.mp hcomap
        exact hpq ((Nat.dvd_prime hq).mp hpdvd |>.resolve_left hp.ne_one)
      have hndvd : ¬ P' ∣ differentIdeal (𝓞 K) (𝓞 K') := by
        intro hd
        exact hnotmem ((Ideal.dvd_iff_le.mp hd) hω_diff)
      have hunram : Algebra.IsUnramifiedAt (𝓞 K) P' := not_dvd_differentIdeal_iff.mp hndvd
      have he1 : P'.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one P' (𝓞 K)
      rw [htower, he1, mul_one]
      refine hP_bound.trans ?_
      split_ifs with h1 h2
      · exact le_rfl
      · simp_all
      · exact by decide
      · exact le_rfl

private lemma hasField_append : ∀ (qs L : List ℕ) (D : ℕ),
    3 ∈ L → (∀ q ∈ qs, q.Prime ∧ q ≠ 2 ∧ q ∉ L) → qs.Nodup →
    HasField L D → HasField (qs ++ L) (D * qs.prod)
  | [], _, D, _, _, _, h => by simpa using h
  | q :: rest, L, D, h3, hprops, hnodup, h => by
    rw [List.nodup_cons] at hnodup
    have hrest : HasField (rest ++ L) (D * rest.prod) :=
      hasField_append rest L D h3
        (fun x hx => hprops x (List.mem_cons_of_mem q hx)) hnodup.2 h
    have hq_prop := hprops q List.mem_cons_self
    have h3' : 3 ∈ rest ++ L := List.mem_append_right rest h3
    have hq_not : q ∉ rest ++ L := by
      rw [List.mem_append]
      exact not_or.mpr ⟨hnodup.1, hq_prop.2.2⟩
    have hcons := hasField_cons h3' hq_prop.1 hq_prop.2.1 hq_not hrest
    simpa only [List.cons_append, List.prod_cons, show (D * rest.prod) * q = D * (q * rest.prod) by ring]
      using hcons

end OMA.SawinH1

open NumberField OMA.SawinH1 SawinUniform
open scoped NumberField

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4.H2 := by
  intro L S nodup props bound bigger
  obtain ⟨M, fM, nM, tM, r, sq, gen, degree, disc, _⟩ :=
    hasField_append L [3] 12 (by decide) (by
      intro q hq
      obtain ⟨pr,ne2,ne3⟩ := props q hq
      exact ⟨pr,ne2,by simpa using ne3⟩) nodup hasField_base
  refine ⟨M,fM,nM,tM,r,sq,gen,degree,?_,?_⟩
  · have hnat := disc.trans (Nat.pow_le_pow_left bound (Module.finrank ℚ M))
    have hr : ((discr M).natAbs : ℝ)^2 ≤ ((2:ℝ)^254)^Module.finrank ℚ M := by
      exact_mod_cast hnat
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [← pow_mul (2:ℝ) 254, show 254 * Module.finrank ℚ M =
      127 * (Module.finrank ℚ M * 2) by ring, pow_mul, pow_mul] at hr
    exact hr
  · intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    obtain ⟨pr,large,small⟩ := bigger p hp
    refine ⟨unramified_radicals r sq gen pr (by omega) ?_ P,
      OMA.SawinLocal.radical_generated_inertia r sq gen pr P⟩
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact Nat.not_dvd_of_pos_of_lt (props q h).1.pos (small q h)
    · have e : q = 3 := List.mem_singleton.mp h
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
