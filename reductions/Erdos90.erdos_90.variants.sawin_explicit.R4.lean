import FormalConjectures.ErdosProblems.«90»

/-!
# Sawin's explicit bound using an absolute class number estimate

This route uses 42 quadratic generators and 376 inert primes, all 1 modulo 4.
The greater multiplicity makes a Minkowski representative and a convergent
series at 17/16 sufficient. It avoids the relative residue estimate.

H1 is the infinite extension input from Sawin, arXiv:2605.20579, Lemma 11.
H2 is the finite multiquadratic construction. H3 is a one-field estimate.
The transfer lemmas below are adapted from @rautej1's R1.H2.R1.H1.R1.
-/
namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4
open NumberField Module Real Filter EuclideanGeometry
open scoped NumberField EuclideanGeometry

/-- The inert case of the totally real tower construction. -/
def H1 : Prop :=
  ∀ (T S : List ℕ), T.Nodup → S.Nodup →
    (∀ q ∈ T, q.Prime ∧ q % 2 = 1) → T.prod % 4 = 3 →
    (∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ ∀ x : ℕ, x*x % p ≠ T.prod % p) →
    4 * (T.length + S.length + 1) ≤ (T.length - 1)^2 →
    ∀ (M : Type) [Field M] [NumberField M] [IsTotallyReal M]
      (r : {q : ℕ // q ∈ T} → M),
      (∀ q, (r q)^2 = (q.val : M)) → Algebra.adjoin ℚ (Set.range r) = ⊤ →
      finrank ℚ M = 2^T.length →
      ∀ N : ℕ, ∃ (F : Type) (_ : Field F) (_ : NumberField F)
        (_ : IsTotallyReal F) (_ : Algebra M F),
        N ≤ finrank ℚ F ∧ differentIdeal (𝓞 M) (𝓞 F) = ⊤ ∧
        ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M),
          Nat.card (P.primesOver (𝓞 F)) = finrank M F

/-- Adjoin the positive square roots. Control the discriminant and all
unramified local degrees away from the radicands. -/
def H2 : Prop :=
  ∀ (L S : List ℕ), L.Nodup → (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) →
    12 * L.prod ≤ 2^254 →
    (∀ p ∈ S, p.Prime ∧ 3 < p ∧ ∀ q ∈ L, q < p) →
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsTotallyReal M)
      (r : {q : ℕ // q ∈ L ++ [3]} → M),
      (∀ q, (r q)^2 = (q.val : M)) ∧ Algebra.adjoin ℚ (Set.range r) = ⊤ ∧
      finrank ℚ M = 2^(L ++ [3]).length ∧
      |(discr M : ℝ)| ≤ ((2:ℝ)^127)^finrank ℚ M ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M),
        P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ ≤ 2

/-- A finite field-to-plane bound. There is no asymptotic class number input. -/
def H3 : Prop :=
  ∀ (S : List ℕ), S.Nodup → S.length = 376 →
    (∀ p ∈ S, p.Prime ∧ p % 4 = 1) → 144 * S.prod^2 + 1 < (2^133)^70 →
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F],
      |(discr F : ℝ)| ≤ ((2:ℝ)^127)^finrank ℚ F →
      (∀ q ∈ ([3,5,7] : List ℕ), ∃ x : F, x^2 = q) →
      (∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F),
        P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ ≤ 2) →
      ∃ U : Finset ℝ², ((2:ℝ)^270)^finrank ℚ F ≤ U.card ∧
        (U.card : ℝ) ^ (1 + 1/70 : ℝ) ≤ (Erdos90.maxUnitDistances U.card : ℝ)

section Transfer
variable {M F : Type*} [Field M] [NumberField M] [Field F] [NumberField F] [Algebra M F]

theorem ef_eq_one_of_split_count (p : Ideal (𝓞 M)) [p.IsPrime]
    (split : Nat.card (p.primesOver (𝓞 F)) = Module.finrank M F)
    (Q : p.primesOver (𝓞 F)) :
    Q.1.ramificationIdx (𝓞 M) = 1 ∧ Q.1.inertiaDeg (𝓞 M) = 1 := by
  classical
  let : Fintype (p.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  let mass := fun q : p.primesOver (𝓞 F) => q.1.ramificationIdx (𝓞 M) * q.1.inertiaDeg (𝓞 M)
  have total : ∑ q : p.primesOver (𝓞 F), mass q = Module.finrank M F := by
    rw [IsFractionRing.finrank_eq (𝓞 M) M (𝓞 F) F]
    exact Ideal.sum_ramification_inertia_eq_finrank p (𝓞 F)
  have ge (q : p.primesOver (𝓞 F)) : 1 ≤ mass q :=
    Nat.mul_pos (Ideal.ramificationIdx_pos q.1 _) (Ideal.inertiaDeg_pos q.1 _)
  have one : mass Q = 1 := by
    by_contra h
    have lt : (∑ _ : p.primesOver (𝓞 F), 1) < ∑ q : p.primesOver (𝓞 F), mass q :=
      Finset.sum_lt_sum (fun q _ => ge q) ⟨Q,Finset.mem_univ _, Nat.lt_of_le_of_ne (ge Q) (Ne.symm h)⟩
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
      ← Nat.card_eq_fintype_card,split,total,lt_self_iff_false] at lt
  exact (mul_eq_one_iff_of_one_le (Ideal.ramificationIdx_pos Q.1 _) (Ideal.inertiaDeg_pos Q.1 _)).mp one

private theorem abs_discr_natAbs (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

theorem baseTower_transfer {S T : List ℕ} {e : ℕ → ℕ} {R : ℝ}
    (root : |(discr M : ℝ)| ≤ R ^ Module.finrank ℚ M)
    (radicals : ∀ q ∈ T, ∃ x : M, x^2=q)
    (base : ∀ p ∈ S, ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
      P.1.ramificationIdx ℤ = e p ∧ P.1.inertiaDeg ℤ ≤ 2)
    (unram : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    (split : ∀ p ∈ S, ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      Q.1.ramificationIdx (𝓞 M) = 1 ∧ Q.1.inertiaDeg (𝓞 M) = 1) :
    |(discr F : ℝ)| ≤ R ^ Module.finrank ℚ F ∧
      (∀ q ∈ T, ∃ x : F, x^2=q) ∧
      (∀ p ∈ S, ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        Q.1.ramificationIdx ℤ = e p ∧ Q.1.inertiaDeg ℤ ≤ 2) := by
  refine ⟨?_,?_,?_⟩
  · have d : (discr F).natAbs = (discr M).natAbs ^ Module.finrank M F := by
      simpa [unram] using natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        M (𝓞 M) F (𝓞 F)
    calc
      |(discr F : ℝ)| = |(discr M : ℝ)| ^ Module.finrank M F := by
        simpa only [abs_discr_natAbs, Nat.cast_pow] using congrArg (Nat.cast (R:=ℝ)) d
      _ ≤ (R ^ Module.finrank ℚ M) ^ Module.finrank M F :=
        pow_le_pow_left₀ (abs_nonneg _) root _
      _ = _ := by rw [← pow_mul,Module.finrank_mul_finrank]
  · intro q hq
    obtain ⟨x,hx⟩ := radicals q hq
    exact ⟨algebraMap M F x, by simpa using congrArg (algebraMap M F) hx⟩
  · intro p hp Q
    let B := Q.1.under (𝓞 M)
    let P := Ideal.primesOver.mk (Ideal.span {(p : ℤ)}) B
    obtain ⟨he,hf⟩ := base p hp P
    obtain ⟨heQ,hfQ⟩ := split p hp Q
    simpa only [Ideal.ramificationIdx_tower (R:=ℤ) B Q.1,Ideal.inertiaDeg_tower (R:=ℤ) B Q.1,
      heQ,hfQ,mul_one] using And.intro he hf

theorem baseTower_of_split_count {S T : List ℕ} {e : ℕ → ℕ} {R : ℝ}
    (root : |(discr M : ℝ)| ≤ R ^ Module.finrank ℚ M)
    (radicals : ∀ q ∈ T, ∃ x : M, x^2=q)
    (base : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
      P.ramificationIdx ℤ = e p ∧ P.inertiaDeg ℤ ≤ 2)
    (unram : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    (split : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
      Nat.card (P.primesOver (𝓞 F)) = Module.finrank M F) :
    |(discr F : ℝ)| ≤ R ^ Module.finrank ℚ F ∧
      (∀ q ∈ T, ∃ x : F, x^2=q) ∧
      (∀ p ∈ S, ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        Q.ramificationIdx ℤ = e p ∧ Q.inertiaDeg ℤ ≤ 2) := by
  obtain ⟨d,r,localData⟩ := baseTower_transfer root radicals
    (fun p hp P => base p hp P.1 P.2) unram (fun p hp Q => by
      let P := Q.1.under (𝓞 M)
      let basePrime := Ideal.primesOver.mk (Ideal.span {(p:ℤ)}) P
      exact ef_eq_one_of_split_count P (split p hp P basePrime.2)
        (Ideal.primesOver.mk P Q.1))
  exact ⟨d,r,fun p hp Q hQ => localData p hp ⟨Q,hQ⟩⟩

end Transfer

lemma nonsquare {p D : ℕ} (pr : p.Prime) (large : 3 < p) (one : p % 4 = 1)
    (test : (D % p)^((p-1)/2) % p = p-1) : ∀ x : ℕ, x*x % p ≠ D % p := by
  intro x hx
  rw [← hx, ← Nat.pow_mod, ← sq, ← pow_mul, show 2*((p-1)/2) = p-1 by omega] at test
  by_cases h : p ∣ x
  · have hz := Nat.mod_eq_zero_of_dvd (dvd_pow h (by omega : p-1 ≠ 0))
    omega
  · have hm := Nat.ModEq.pow_card_sub_one_eq_one pr (pr.coprime_iff_not_dvd.mpr h).symm
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
    omega

lemma small_factor_test {p : ℕ} (lo : 191 < p) (hi : p < 14400)
    (cop : Nat.gcd p (Nat.factorial 120) = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm le dvd
  have bound : Nat.sqrt p < 120 := Nat.sqrt_lt.mpr (by omega)
  have h := Nat.dvd_gcd dvd (Nat.dvd_factorial (by omega) (by omega : m ≤ 120))
  rw [cop] at h
  have := Nat.le_of_dvd (by decide) h
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → type_of% @Erdos90.erdos_90.variants.sawin_explicit := by
  intro tower base finite
  let L : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191]
  let T := L ++ [3]
  let S : List ℕ :=
    [197,241,257,313,373,389,409,421,449,457,461,541,557,569,577,593,
     617,641,673,757,761,797,821,829,853,857,881,929,937,1021,1033,1129,
     1181,1213,1229,1249,1277,1301,1373,1381,1433,1493,1601,1693,1697,1709,1733,1741,
     1753,1777,1801,1861,1873,1889,1949,1973,1993,2053,2069,2081,2089,2137,2141,2153,
     2221,2237,2269,2297,2309,2333,2357,2377,2389,2393,2441,2477,2549,2557,2593,2693,
     2741,2777,2801,2833,2861,2897,2909,2953,2957,2969,3037,3049,3061,3089,3109,3121,
     3137,3169,3209,3217,3221,3253,3301,3329,3361,3373,3389,3433,3449,3461,3469,3529,
     3533,3541,3593,3613,3637,3697,3701,3769,3793,3797,3881,3889,3929,4021,4073,4093,
     4133,4157,4217,4229,4241,4289,4297,4337,4349,4373,4397,4421,4441,4457,4481,4493,
     4549,4649,4729,4793,4813,4861,4877,4937,4957,4969,4993,5021,5077,5113,5189,5197,
     5209,5261,5273,5297,5309,5381,5393,5417,5437,5449,5477,5501,5521,5569,5581,5693,
     5701,5741,5857,5881,6073,6113,6121,6197,6217,6221,6229,6301,6353,6389,6421,6449,
     6473,6481,6521,6661,6673,6781,6833,6857,6977,6997,7001,7013,7057,7069,7121,7129,
     7253,7297,7309,7349,7417,7481,7489,7517,7537,7541,7589,7681,7817,7853,7901,7937,
     7949,7993,8009,8053,8101,8117,8161,8233,8273,8293,8297,8329,8377,8389,8429,8501,
     8513,8581,8669,8693,8713,8737,8753,8761,8837,8861,8893,8929,8969,9001,9013,9029,
     9041,9049,9173,9241,9257,9277,9281,9293,9341,9433,9437,9497,9533,9601,9649,9677,
     9949,9973,10009,10037,10093,10133,10141,10177,10253,10273,10301,10321,10333,10337,10433,10501,
     10513,10529,10597,10601,10613,10733,10753,10781,10789,10861,10949,10957,10993,11093,11117,11149,
     11173,11177,11197,11257,11261,11321,11329,11353,11369,11393,11489,11549,11597,11617,11621,11633,
     11777,11833,11897,11969,11981,12037,12041,12277,12301,12329,12373,12377,12401,12409,12421,12457,
     12517,12553,12569,12613,12641,12653,12689,12697,12713,12721,12821,12893,12953,12973,13001,13037,
     13109,13121,13177,13229,13241,13297,13309,13381,13397,13421,13441,13513,13553,13577,13597,13613,
     13633,13649,13669,13681,13693,13709,13729,13781]
  have aux : T.Nodup ∧ (∀ q ∈ T, q.Prime ∧ q % 2 = 1) ∧ T.prod % 4 = 3 ∧
      L.Nodup ∧ (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧ 12 * L.prod ≤ 2^254 ∧
      (∀ q ∈ L, q ≤ 191) ∧ ∀ q ∈ ([3,5,7] : List ℕ), q ∈ T := by
    unfold T L
    decide +kernel
  obtain ⟨tn,odd,parity,ln,lp,dc,small,sub⟩ := aux
  have sorted : S.IsChain (· < ·) := by unfold S; decide +kernel
  have sn := sorted.pairwise.nodup
  have budget : 4 * (T.length + S.length + 1) ≤ (T.length - 1)^2 := by
    unfold T L S
    decide +kernel
  have len : S.length = 376 := by unfold S; decide +kernel
  have cost : 144 * S.prod^2 + 1 < (2^133)^70 := by unfold S; decide +kernel
  have tests : S.all (fun p => decide (191 < p ∧ p < 14400 ∧ p % 4 = 1 ∧
      Nat.gcd p (Nat.factorial 120) = 1 ∧ (T.prod % p)^((p-1)/2) % p = p-1)) = true := by
    unfold T L S
    decide +kernel
  have info (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ 191 < p ∧ p % 4 = 1 ∧ ∀ x : ℕ, x*x % p ≠ T.prod % p := by
    obtain ⟨lo,hi,one,cop,test⟩ := of_decide_eq_true (List.all_eq_true.mp tests p hp)
    have pr := small_factor_test lo hi cop
    exact ⟨pr,lo,one,nonsquare pr (by omega) one test⟩
  obtain ⟨M,fM,nM,tM,r,sq,gen,degree,root,localM⟩ := base L S ln lp dc (by
    intro p hp
    obtain ⟨pr,lo,_⟩ := info p hp
    exact ⟨pr,by omega,fun q hq => (small q hq).trans_lt lo⟩)
  have ext := tower T S tn sn odd parity
    (fun p hp => ⟨(info p hp).1,(info p hp).2.2⟩) budget M r sq gen degree
  have rad : ∀ q ∈ ([3,5,7] : List ℕ), ∃ x : M, x^2=q :=
    fun q hq => ⟨r ⟨q,sub q hq⟩,sq _⟩
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨D,hD⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (by decide : (270:ℕ) ≠ 0))).eventually
      (eventually_gt_atTop (N:ℝ))).exists_forall_of_atTop
  obtain ⟨F,fF,nF,rF,alg,large,unram,split⟩ := ext D
  obtain ⟨disc,radF,localF⟩ := baseTower_of_split_count (S := S) (e := fun _ => 1)
    root rad localM unram split
  obtain ⟨U,size,pairs⟩ := finite S sn len
    (fun p hp => ⟨(info p hp).1,(info p hp).2.2.1⟩) cost F disc radF localF
  have gt : N < U.card := Nat.cast_lt.mp ((hD _ large).trans_le size)
  have hn1 : (1:ℝ) ≤ U.card := by exact_mod_cast (by omega : 1 ≤ U.card)
  exact ⟨U.card, (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num :
    (1.014114 : ℝ) ≤ 1 + 1/70)).trans pairs, gt⟩

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4
