import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1
import Mathlib

/-! Triviality of inertia over the real quadratic subfield.
A sign change of a single generator forces a sign change of the product
of all the others. Their coprime radicands exclude odd residue characteristic.
At 2, one of the two radicands is 1 mod 4 and admits a half-integral generator. -/
namespace SawinTower
open NumberField Polynomial
open scoped NumberField
variable {M E : Type} [Field M] [NumberField M] [Field E] [Algebra E M]
  (P : Ideal (𝓞 M)) [P.IsPrime] (σ : Gal(M/E))
  (inertia : ∀ u : 𝓞 M, ∃ z ∈ P, (z : M) = σ (u : M) - u)

include inertia in
theorem flip_mem {x : M} {a : ℕ} (sq : x^2 = a) (neg : σ x = -x) :
    (2:𝓞 M) ∈ P ∨ (a:𝓞 M) ∈ P := by
  have hi : IsIntegral ℤ x := by
    refine ⟨(X^2 - C (a:ℤ) : ℤ[X]),monic_X_pow_sub_C _ (by decide),?_⟩
    simp [sq]
  obtain ⟨z,hz,eq⟩ := inertia ⟨x,hi⟩
  change (z:M) = σ x - x at eq
  have he : z^2 = (2:𝓞 M)^2 * a := by
    apply Subtype.ext
    change (z:M)^2 = (2:M)^2 * (a:M)
    rw [eq,neg,← sq]
    ring
  have hm := P.mul_mem_left z hz
  rw [← pow_two,he] at hm
  exact ((inferInstance : P.IsPrime).mem_or_mem hm).imp
    (fun h => (inferInstance : P.IsPrime).mem_of_pow_mem 2 h) id

include inertia in
theorem no_dyadic_flip {x : M} {a : ℕ} (sq : x^2 = a) (neg : σ x = -x)
    (one : a % 4 = 1) (dyadic : (2:𝓞 M) ∈ P) : False := by
  let j := a / 4
  have ha : a = 4*j+1 := by unfold j; omega
  let y := (1+x)/2
  have hy : y^2 = y + j := by
    rw [ha] at sq
    push_cast at sq
    unfold y
    linear_combination sq / 4
  have hi : IsIntegral ℤ y := by
    refine ⟨(X^2 - (X+C (j:ℤ)) : ℤ[X]),monic_X_pow_sub (by rw [degree_X_add_C]; norm_num),?_⟩
    simp [hy]
  obtain ⟨z,hz,eq⟩ := inertia ⟨y,hi⟩
  change (z:M) = σ y - y at eq
  have ez : (z:M) = -x := by rw [eq]; unfold y; rw [map_div₀,map_add,map_one,neg,map_ofNat]; ring
  have rel : z*z - (2*j)*2 = (1:𝓞 M) := by
    apply Subtype.ext
    change (z:M)*(z:M) - (2*(j:M))*2 = 1
    rw [ez, neg_mul_neg, ← pow_two,sq,ha]
    push_cast
    ring
  apply (inferInstance : P.IsPrime).ne_top
  rw [Ideal.eq_top_iff_one, ← rel]
  exact P.sub_mem (P.mul_mem_left z hz) (P.mul_mem_left _ dyadic)

include inertia in
theorem fixed_of_product {x y : M} {a b : ℕ} (hx : x^2 = a) (hy : y^2 = b)
    (cop : a.Coprime b) (mod4 : (a*b) % 4 = 3) (fixed : σ (x*y) = x*y) : σ x = x := by
  have hs : (σ x)^2 = x^2 := by rw [← map_pow,hx,map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  by_cases nz : x = 0
  · simp [nz]
  have neg : σ y = -y := by
    rw [map_mul,h,neg_mul,neg_eq_iff_eq_neg,← mul_neg] at fixed
    exact mul_left_cancel₀ nz fixed
  have two : (2:𝓞 M) ∈ P := by
    by_contra hn
    have ha := (flip_mem P σ inertia hx h).resolve_left hn
    have hb := (flip_mem P σ inertia hy neg).resolve_left hn
    have hc : IsCoprime (a:𝓞 M) (b:𝓞 M) := by
      simpa using cop.isCoprime.map (algebraMap ℤ (𝓞 M))
    obtain ⟨u,v,e⟩ := hc
    exact (inferInstance : P.IsPrime).ne_top ((Ideal.eq_top_iff_one P).mpr
      (e ▸ P.add_mem (P.mul_mem_left u ha) (P.mul_mem_left v hb)))
  have parity : a % 4 = 1 ∨ b % 4 = 1 := by
    rw [Nat.mul_mod] at mod4
    have ha := Nat.mod_lt a (by decide : 0 < 4)
    have hb := Nat.mod_lt b (by decide : 0 < 4)
    generalize a % 4 = c at *
    generalize b % 4 = d at *
    interval_cases c <;> interval_cases d <;> omega
  rcases parity with pa | pb
  · exact (no_dyadic_flip P σ inertia hx h pa two).elim
  · exact (no_dyadic_flip P σ inertia hy neg pb two).elim


end SawinTower

/-! The genus field is unramified over the product quadratic field. -/
namespace SawinTower
open NumberField Polynomial
open scoped NumberField
variable {M E : Type} [Field M] [NumberField M] [Field E] [NumberField E] [Algebra E M]

theorem trivial_inertia_unramified [IsGalois E M]
    (h : ∀ (P : Ideal (𝓞 M)) [P.IsMaximal] (σ : Gal(M/E)),
      (∀ u : 𝓞 M, ∃ z ∈ P, (z:M) = σ (u:M) - u) → σ = 1) :
    differentIdeal (𝓞 E) (𝓞 M) = ⊤ := by
  classical
  by_contra bad
  obtain ⟨P,hP,hDP⟩ := Ideal.exists_le_maximal _ bad
  let : P.IsPrime := hP.isPrime
  let Q := P.under (𝓞 E)
  let : Q.IsMaximal := Ideal.IsMaximal.under (𝓞 E) P
  let : Q.IsPrime := (inferInstance : Q.IsMaximal).isPrime
  let : P.LiesOver Q := ⟨rfl⟩
  let : Finite Q.ResidueField := Finite.of_surjective
    (algebraMap (𝓞 E ⧸ Q) Q.ResidueField) (by
      intro z
      obtain ⟨x,rfl⟩ := Ideal.algebraMap_residueField_surjective Q z
      exact ⟨algebraMap (𝓞 E) (𝓞 E ⧸ Q) x,
        (IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 E ⧸ Q) _ x).symm⟩)
  apply (not_dvd_differentIdeal_iff (A := 𝓞 E) (P := P)).mpr _ (Ideal.dvd_iff_le.mpr hDP)
  apply Ideal.ramificationIdx_eq_one_iff.mp
  let : MulSemiringAction Gal(M/E) (𝓞 M) :=
    IsIntegralClosure.MulSemiringAction (𝓞 E) E M (𝓞 M)
  let := IsGaloisGroup.of_isFractionRing Gal(M/E) (𝓞 E) (𝓞 M) E M
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx Q P Gal(M/E),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/E)) Q P]
  refine Nat.card_eq_one_iff_exists.mpr ⟨1,fun σ => Subtype.ext (h P σ.val ?_)⟩
  intro u
  refine ⟨σ.val • u - u,σ.property u,?_⟩
  exact congrArg (fun v : M => v - u) (algebraMap_galRestrict_apply (𝓞 E) σ.val u)

theorem square_product {T : Finset ℕ} (r : ℕ → M) (sq : ∀ q ∈ T, (r q)^2 = q) :
    (∏ q ∈ T, r q)^2 = ((∏ q ∈ T, q : ℕ) : M) := by
  rw [← Finset.prod_pow, Nat.cast_prod]
  exact Finset.prod_congr rfl sq

theorem genus_unramified [IsGalois E M]
    (T : Finset ℕ) (pr : ∀ q ∈ T, Nat.Prime q) (parity : (∏ q ∈ T, q) % 4 = 3)
    (r : ℕ → M) (sq : ∀ q ∈ T, (r q)^2 = q) (gen : Algebra.adjoin ℚ (r '' (T:Set ℕ)) = ⊤)
    (fixed : ∀ σ : Gal(M/E), σ (∏ q ∈ T, r q) = ∏ q ∈ T, r q) :
    differentIdeal (𝓞 E) (𝓞 M) = ⊤ := by
  apply trivial_inertia_unramified
  intro P _ σ hσ
  apply AlgEquiv.restrictScalars_injective ℚ
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  rintro _ ⟨q,hq,rfl⟩
  let U := T.erase q
  have cop : q.Coprime (∏ i ∈ U, i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    exact (pr q hq).coprime_iff_not_dvd.mpr fun dvd =>
      ne ((Nat.prime_dvd_prime_iff_eq (pr q hq) (pr i mem)).mp dvd).symm
  have hy : (∏ i ∈ U, r i)^2 = ((∏ i ∈ U, i : ℕ) : M) :=
    square_product r (fun i hi => sq i (Finset.mem_erase.mp hi).2)
  refine fixed_of_product P σ hσ (sq q hq) hy cop ?_ ?_
  · exact (congrArg (· % 4) (T.mul_prod_erase (fun i => i) hq)).trans parity
  · unfold U
    rw [T.mul_prod_erase r hq, fixed]


end SawinTower

/-! Real quadratic base and genus field for a list of odd primes. -/
namespace SawinTower
open NumberField Module Polynomial
open scoped NumberField IntermediateField

theorem genus_field {T : List ℕ} (nodup : T.Nodup) (pr : ∀ q ∈ T, Nat.Prime q)
    (parity : T.prod % 4 = 3)
    (M : Type) [Field M] [NumberField M] [IsTotallyReal M]
    (r : {q : ℕ // q ∈ T} → M) (sq : ∀ q, (r q)^2 = (q.val : M))
    (gen : Algebra.adjoin ℚ (Set.range r) = ⊤) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsTotallyReal E)
      (_ : Algebra E M) (_ : IsGalois E M),
      finrank ℚ E ≤ 2 ∧ (∃ y : E, y^2 = T.prod) ∧
      (∀ σ : Gal(M/E), σ^2 = 1) ∧ differentIdeal (𝓞 E) (𝓞 M) = ⊤ := by
  classical
  let s : ℕ → M := fun q => if h : q ∈ T then r ⟨q,h⟩ else 0
  have hs : ∀ q ∈ T.toFinset, (s q)^2 = q := by
    intro q h
    have hm := List.mem_toFinset.mp h
    simpa only [s,dif_pos hm] using sq ⟨q,hm⟩
  have image : s '' (T.toFinset : Set ℕ) = Set.range r := by
    ext x
    constructor
    · rintro ⟨q,h,rfl⟩
      have hq := List.mem_toFinset.mp h
      exact ⟨⟨q,hq⟩,by simp [s,hq]⟩
    · rintro ⟨q,rfl⟩
      exact ⟨q.val,List.mem_toFinset.mpr q.property,by simp [s,q.property]⟩
  have prod : ∏ q ∈ T.toFinset, q = T.prod := by
    rw [List.prod_toFinset _ nodup]
    simp
  let z := ∏ q ∈ T.toFinset, s q
  have hz : z^2 = T.prod := by rw [← prod]; exact square_product s hs
  let E := ℚ⟮z⟯
  letI : NumberField E := NumberField.of_module_finite ℚ E
  letI : IsTotallyReal E := IsTotallyReal.of_algebra E M
  have quad : ∀ x ∈ Set.range r, ∃ b : ℚ, x^2 = algebraMap ℚ M b := by
    rintro _ ⟨q,rfl⟩
    exact ⟨q.val,by simpa using sq q⟩
  letI : IsGalois ℚ M := OMA.SawinLocal.galois_of_quadratic_generators _ gen quad
  letI : IsGalois E M := IsGalois.tower_top_of_isGalois ℚ E M
  have deg : finrank ℚ E ≤ 2 := by
    let f : ℚ[X] := X^2-C (T.prod:ℚ)
    have van : aeval z f = 0 := by
      simp only [f,map_sub,map_pow,aeval_X,aeval_C,hz,map_natCast,sub_self]
    have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
    rw [show finrank ℚ E = _ from IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) z)]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ z van) mon.ne_zero).trans
      (le_of_eq natDegree_X_pow_sub_C)
  let y : E := ⟨z,IntermediateField.mem_adjoin_simple_self ℚ z⟩
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    deg,⟨y,?_⟩,?_,?_⟩
  · apply (algebraMap E M).injective
    rw [map_pow,map_natCast]
    exact hz
  · intro σ
    apply AlgEquiv.restrictScalars_injective ℚ
    exact OMA.SawinLocal.exponent_two_of_quadratic_generators _ gen quad (σ.restrictScalars ℚ)
  · exact genus_unramified T.toFinset (fun q h => pr q (List.mem_toFinset.mp h))
      (prod.symm ▸ parity) s hs (by rw [image,gen]) (fun σ => σ.commutes y)


end SawinTower

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1.H4 := by
  intro T
  exact SawinTower.genus_field (T:=T)
