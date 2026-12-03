import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R4
import Mathlib

/-!
# A finite criterion for the real tower

H1 is a finite form of the arithmetic relation bound. A and C are the
spaces of additive characters and 2-cocycles for the trivial module over
the two-element field. D is the coboundary. No primes are prescribed in H1.
H2 is finite Golod–Shafarevich with the elementary quotient estimate.
H3 kills one Frobenius per rational prime in a central elementary extension.
H4 constructs the genus field over the product quadratic subfield.
The local degree lemmas below are adapted from @rautej1's R1.H2.R1.H1.R1.
-/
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

/-! Transferring unramifiedness and complete splitting along a tower.
The first two lemmas are from @rautej1's R1.H2.R1.H1.R1. -/
namespace OMA.SawinLocal
open NumberField Polynomial
open scoped NumberField

theorem inertia_ge_two_of_no_hom {F : Type*} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (h : ¬ Nonempty (𝓞 F →+* ZMod p))
    (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    2 ≤ P.inertiaDeg ℤ := by
  classical
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have pprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let : pI.IsPrime := (Ideal.span_singleton_prime pprime.ne_zero).mpr pprime
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal (by simp [pI,hp.ne_zero])
  let : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R:=ℤ) P (by
    change (P.under ℤ).IsMaximal
    rw [← Ideal.over_def P pI]
    infer_instance)
  have pos := Ideal.inertiaDeg_pos P ℤ
  by_contra! hl
  have one : P.inertiaDeg ℤ = 1 := by omega
  have card := Ideal.absNorm_eq_pow_inertiaDeg' P hp
  change Nat.card (𝓞 F ⧸ P) = p ^ pI.inertiaDeg' P at card
  rw [Ideal.inertiaDeg'_eq_inertiaDeg pI P,one,pow_one] at card
  let := Nat.finite_of_card_ne_zero (card ▸ hp.ne_zero)
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let e := ZMod.ringEquivOfPrime (𝓞 F ⧸ P) hp (by rwa [← Nat.card_eq_fintype_card])
  exact h ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk P)⟩

theorem odd_radical_inertia {F : Type*} [Field F] [NumberField F]
    {p q : ℕ} (hp : p.Prime) (h : ∀ a : ZMod p, a^2 ≠ (q : ZMod p))
    (t : F) (ht : t^2 = q) (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] : 2 ≤ P.inertiaDeg ℤ := by
  apply inertia_ge_two_of_no_hom hp _ P
  rintro ⟨g⟩
  have hi : IsIntegral ℤ t := by
    refine ⟨(X^2-C (q : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [ht]
  let y : 𝓞 F := ⟨t,hi⟩
  have hy : y^2 = (q : 𝓞 F) := by ext; exact ht
  exact h (g y) (by simpa using congrArg g hy)

end OMA.SawinLocal

namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E M F : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [Field F] [NumberField F]

theorem unramified_over_middle [Algebra E M] [Algebra M F] [Algebra E F] [IsScalarTower E M F]
    (h : differentIdeal (𝓞 E) (𝓞 F) = ⊤) : differentIdeal (𝓞 M) (𝓞 F) = ⊤ := by
  let : IsScalarTower (𝓞 E) (𝓞 M) (𝓞 F) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E M F (x:E))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 M) (𝓞 F)] at h
  exact top_unique (h.ge.trans Ideal.mul_le_left)

theorem lower_inertia {D p : ℕ} (hp : p.Prime)
    (ns : ∀ x : ℕ, x*x % p ≠ D % p)
    (y : M) (sq : y^2 = D)
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (Ideal.span {(p:ℤ)})] :
    2 ≤ P.inertiaDeg ℤ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  refine OMA.SawinLocal.odd_radical_inertia hp ?_ y sq P
  intro x h
  apply ns x.val
  simpa [pow_two,ZMod.val_mul,ZMod.val_natCast] using congrArg ZMod.val h

theorem local_index_one [Algebra M F] (h : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] : Q.ramificationIdx (𝓞 M) = 1 := by
  have un : Algebra.IsUnramifiedAt (𝓞 M) Q := by
    apply not_dvd_differentIdeal_iff.mp
    rw [Ideal.dvd_iff_le,h]
    exact fun le => (inferInstance : Q.IsPrime).ne_top (top_unique le)
  exact Ideal.ramificationIdx_eq_one _ _

theorem complete_splitting [Algebra M F] (h : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    {p : ℕ} (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (Ideal.span {(p:ℤ)})]
    (lo : 2 ≤ P.inertiaDeg ℤ)
    (hi : ∀ Q ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), Q.inertiaDeg ℤ ≤ 2) :
    Nat.card (P.primesOver (𝓞 F)) = finrank M F := by
  classical
  let : Fintype (P.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver P).fintype
  have each (Q : P.primesOver (𝓞 F)) : Q.1.ramificationIdx (𝓞 M) * Q.1.inertiaDeg (𝓞 M) = 1 := by
    let : Q.val.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.trans Q.val P _
    have bound := hi Q.val ⟨inferInstance,inferInstance⟩
    rw [Ideal.inertiaDeg_tower (R := ℤ) P Q.val] at bound
    rw [local_index_one h Q.val,one_mul]
    have pos := Ideal.inertiaDeg_pos Q.val (𝓞 M)
    nlinarith
  have mass := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 F)
  rw [IsFractionRing.finrank_eq (𝓞 M) M (𝓞 F) F]
  simpa only [each,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    using mass


end SawinTower
namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1
open NumberField Module SawinTower
open scoped NumberField

/-- Finite arithmetic input, with the two real places included in the bound. -/
def H1 : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    let G := Gal(F/E)
    let k := ZMod 2
    ∀ (A : Submodule k (G → k)) (C : Submodule k (G × G → k))
      (D : (G → k) →ₗ[k] (G × G → k)),
    (∀ b, b ∈ A ↔ ∀ g h, b (g*h) = b g + b h) →
    (∀ c, c ∈ C ↔ ∀ g h j, c (h,j) - c (g*h,j) + c (g,h*j) - c (g,h) = 0) →
    (∀ b g h, D b (g,h) = b h - b (g*h) + b g) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      (∀ σ : Gal(L/F), σ^2 = 1 ∧ σ.restrictScalars E ∈ Subgroup.center Gal(L/E)) ∧
      2^finrank k (C.map (LinearMap.range D).mkQ) ≤ 2^(finrank k A + 2) * finrank F L

/-- A finite group with a large elementary quotient needs many relations. -/
def H2 : Prop :=
  ∀ (E M F : Type) [Field E] [NumberField E] [Field M] [NumberField M]
    [Field F] [NumberField F] [Algebra E M] [Algebra M F] [Algebra E F] [IsScalarTower E M F]
    [IsGalois E M] [IsGalois E F] (t s : ℕ),
    finrank ℚ E ≤ 2 → finrank ℚ M = 2^t →
    (∀ σ : Gal(M/E), σ^2 = 1) → IsPGroup 2 Gal(F/E) →
    4*(t+s+1) ≤ (t-1)^2 →
    let G := Gal(F/E)
    let k := ZMod 2
    ∃ (A : Submodule k (G → k)) (C : Submodule k (G × G → k))
      (D : (G → k) →ₗ[k] (G × G → k)),
    (∀ b, b ∈ A ↔ ∀ g h, b (g*h) = b g + b h) ∧
    (∀ c, c ∈ C ↔ ∀ g h j, c (h,j) - c (g*h,j) + c (g,h*j) - c (g,h) = 0) ∧
    (∀ b g h, D b (g,h) = b h - b (g*h) + b g) ∧
    finrank k A + s + 2 < finrank k (C.map (LinearMap.range D).mkQ)

/-- Preserve the residue-degree bounds at an index cost at most two per prime. -/
def H3 : Prop :=
  ∀ (E F L : Type) [Field E] [NumberField E] [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
    [IsGalois E L] [IsTotallyReal L], finrank ℚ E ≤ 2 →
    ∀ S : List ℕ, (∀ p ∈ S, p.Prime) →
    (∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ) →
    (∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), P.inertiaDeg ℤ ≤ 2) →
    IsPGroup 2 Gal(L/E) → differentIdeal (𝓞 E) (𝓞 L) = ⊤ →
    (∀ σ : Gal(L/F), σ^2 = 1 ∧ σ.restrictScalars E ∈ Subgroup.center Gal(L/E)) →
    2^S.length < finrank F L →
    ∃ (J : Type) (_ : Field J) (_ : NumberField J) (_ : IsTotallyReal J)
      (_ : Algebra E J) (_ : IsGalois E J) (_ : F →ₐ[E] J),
      finrank ℚ F < finrank ℚ J ∧ IsPGroup 2 Gal(J/E) ∧ differentIdeal (𝓞 E) (𝓞 J) = ⊤ ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 J), P.inertiaDeg ℤ ≤ 2

/-- A multiquadratic field is unramified over this quadratic subfield. -/
def H4 : Prop :=
  ∀ T : List ℕ, T.Nodup → (∀ q ∈ T, Nat.Prime q) → T.prod % 4 = 3 →
    ∀ (M : Type) [Field M] [NumberField M] [IsTotallyReal M]
      (r : {q : ℕ // q ∈ T} → M), (∀ q, (r q)^2 = (q.val : M)) →
    Algebra.adjoin ℚ (Set.range r) = ⊤ →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsTotallyReal E)
      (_ : Algebra E M) (_ : IsGalois E M),
      finrank ℚ E ≤ 2 ∧ (∃ y : E, y^2 = T.prod) ∧
      (∀ σ : Gal(M/E), σ^2 = 1) ∧ differentIdeal (𝓞 E) (𝓞 M) = ⊤

theorem unbounded (supply : H1) (gs : H2) (cut : H3) {E M : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field M] [NumberField M] [IsTotallyReal M] [Algebra E M] [IsGalois E M]
    (base : finrank ℚ E ≤ 2) {t : ℕ} (size : finrank ℚ M = 2^t)
    (exp : ∀ σ : Gal(M/E), σ^2 = 1) (unram : differentIdeal (𝓞 E) (𝓞 M) = ⊤)
    (S : List ℕ) (nodup : S.Nodup) (pr : ∀ p ∈ S, p.Prime ∧ p % 4 = 1)
    (inert : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ)
    (small : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M), P.inertiaDeg ℤ ≤ 2)
    (count : 4*(t+S.length+1) ≤ (t-1)^2) (N : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsTotallyReal F) (_ : Algebra E F)
      (_ : IsGalois E F) (_ : M →ₐ[E] F), N ≤ finrank ℚ F ∧ IsPGroup 2 Gal(F/E) ∧
      differentIdeal (𝓞 E) (𝓞 F) = ⊤ ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), P.inertiaDeg ℤ ≤ 2 := by
  induction N with
  | zero =>
    exact ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      AlgHom.id E M,Nat.zero_le _,fun σ => ⟨1,by rw [pow_one,exp]⟩,unram,small⟩
  | succ N ih =>
    obtain ⟨F,fF,nF,rF,aF,gF,ι,ge,pg,ur,localF⟩ := ih
    let : Algebra M F := ι.toRingHom.toAlgebra
    let : IsScalarTower E M F := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
    obtain ⟨A,C,D,ha,hc,hd,excess⟩ := gs E M F t S.length base size exp pg count
    obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,central,bound⟩ := supply E F base pg ur A C D ha hc hd
    have large : 2^S.length < finrank F L := by
      by_contra! le
      have cmp := bound.trans (Nat.mul_le_mul_left _ le)
      rw [← pow_add] at cmp
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cmp
      omega
    obtain ⟨J,fJ,nJ,rJ,aJ,gJ,φ,big,pJ,urJ,localJ⟩ :=
      cut E F L base S (fun p hp => (pr p hp).1) inert localF pL uL central large
    exact ⟨J,fJ,nJ,rJ,aJ,gJ,φ.comp ι,by omega,pJ,urJ,localJ⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4.H1 := by
  intro supply gs cut genus
  intro T S tn sn tp parity pr count M _ _ _ r sq gen size N
  obtain ⟨E,fE,nE,rE,aE,gE,deg,⟨y,hy⟩,exp,unram⟩ :=
    genus T tn (fun q h => (tp q h).1) parity M r sq gen
  have inert : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ := by
    intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    exact lower_inertia (pr p hp).1 (pr p hp).2.2 y hy P
  have small : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M), P.inertiaDeg ℤ ≤ 2 := by
    intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    exact OMA.SawinLocal.radical_generated_inertia r sq gen (pr p hp).1 P
  obtain ⟨F,fF,nF,rF,aF,gF,ι,ge,pg,ur,loc⟩ :=
    unbounded supply gs cut deg size exp unram S sn (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) inert small count N
  let : Algebra M F := ι.toRingHom.toAlgebra
  let : IsScalarTower E M F := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have diff := unramified_over_middle (M := M) ur
  refine ⟨F,fF,nF,rF,inferInstance,ge,diff,?_⟩
  intro p hp P hP
  let : P.IsPrime := hP.1
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
  have hy' : (algebraMap E M y)^2 = (T.prod : M) := by rw [← map_pow,hy,map_natCast]
  exact complete_splitting diff P
    (lower_inertia (pr p hp).1 (pr p hp).2.2 _ hy' P) (loc p hp)
end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1
