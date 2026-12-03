import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1
import Mathlib

/-! One lifted Frobenius per inert rational prime suffices. Its fixed
field has residue degree at most two at the chosen place. -/
namespace SawinTower
open NumberField Module Polynomial
open scoped NumberField

theorem roots_bound (k : Type) [Field k] [Finite k] {n : ℕ} (hn : 1 < n)
    (fixed : ∀ x : k, x^n = x) : Nat.card k ≤ n := by
  classical
  let f : k[X] := X^n - X
  have deg : f.natDegree = n := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X,natDegree_X_pow]; exact hn),
      natDegree_X_pow]
  have ne : f ≠ 0 := by intro h; rw [h,natDegree_zero] at deg; omega
  have all : ∀ x : k, x ∈ f.roots := fun x =>
    (Polynomial.mem_roots ne).mpr (by simp [Polynomial.IsRoot,f,fixed])
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  exact (Finset.card_le_card (t := f.roots.toFinset) (fun x _ => Multiset.mem_toFinset.mpr (all x))).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans_eq deg))

variable {E F L J : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Field L] [NumberField L] [Field J] [NumberField J]

theorem residue_card {p : ℕ} (pr : p.Prime) (P : Ideal (𝓞 F)) [P.IsPrime] [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p:ℤ)})] :
    Nat.card (𝓞 F ⧸ P) = p ^ P.inertiaDeg ℤ := by
  have hp := Nat.prime_iff_prime_int.mp pr
  let : (Ideal.span {(p:ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal (by simp [pr.ne_zero])
  have card := Ideal.absNorm_eq_pow_inertiaDeg' P pr
  change Nat.card (𝓞 F ⧸ P) = p ^ (Ideal.span {(p:ℤ)}).inertiaDeg' P at card
  rwa [Ideal.inertiaDeg'_eq_inertiaDeg] at card

theorem frobenius_lift [Algebra F L] [IsGalois F L]
    {p : ℕ} (pr : p.Prime) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p:ℤ)})]
    (hi : ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), P.inertiaDeg ℤ ≤ 2) :
    ∃ (σ : Gal(L/F)) (n : ℕ), 1 < n ∧ n ≤ p^2 ∧
      ∀ x : 𝓞 L, ∃ u : 𝓞 L, (u:L) = σ (x:L) ∧ u - x^n ∈ Q := by
  classical
  let P := Q.under (𝓞 F)
  let : P.IsMaximal := Ideal.IsMaximal.under (𝓞 F) Q
  let : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  let : Q.LiesOver P := ⟨rfl⟩
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.tower_bot Q P _
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let := Fintype.ofFinite (𝓞 L ⧸ Q)
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field Q
  let : MulSemiringAction Gal(L/F) (𝓞 L) := IsIntegralClosure.MulSemiringAction (𝓞 F) F L (𝓞 L)
  let := IsGaloisGroup.of_isFractionRing Gal(L/F) (𝓞 F) (𝓞 L) F L
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ P) (𝓞 L ⧸ Q)
  obtain ⟨τ,hτ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(L/F) P Q frob
  refine ⟨τ.val,Fintype.card (𝓞 F ⧸ P), Fintype.one_lt_card, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card,residue_card pr]
    exact Nat.pow_le_pow_right pr.pos (hi P ⟨inferInstance,inferInstance⟩)
  intro x
  refine ⟨τ.val • x,algebraMap_galRestrict_apply (𝓞 F) τ.val x,Ideal.Quotient.eq.mp ?_⟩
  change Ideal.Quotient.mk Q (τ • x) = _
  rw [map_pow,← Ideal.Quotient.stabilizerHom_apply Q P Gal(L/F) τ x,hτ]
  exact FiniteField.frobeniusAlgEquivOfAlgebraic_apply _ _ _

theorem small_fixed_residue [Algebra J L] [Algebra F L] {p : ℕ} (pr : p.Prime)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p:ℤ)})]
    (σ : Gal(L/F)) {n : ℕ} (pos : 1 < n) (bound : n ≤ p^2)
    (frob : ∀ x : 𝓞 L, ∃ u : 𝓞 L, (u:L) = σ (x:L) ∧ u - x^n ∈ Q)
    (fixed : ∀ x : J, σ (algebraMap J L x) = algebraMap J L x) :
    (Q.under (𝓞 J)).inertiaDeg ℤ ≤ 2 := by
  classical
  let P := Q.under (𝓞 J)
  let : P.IsMaximal := Ideal.IsMaximal.under (𝓞 J) Q
  let : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  let : Q.LiesOver P := ⟨rfl⟩
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.tower_bot Q P _
  let := Ideal.Quotient.field P
  apply (Nat.pow_le_pow_iff_right pr.one_lt).mp
  change p^P.inertiaDeg ℤ ≤ _
  rw [← residue_card pr]
  refine (roots_bound _ pos ?_).trans bound
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  symm
  rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_of_liesOver Q P,map_sub,map_pow]
  obtain ⟨u,hu,mem⟩ := frob (algebraMap (𝓞 J) (𝓞 L) y)
  have eq : u = algebraMap (𝓞 J) (𝓞 L) y := Subtype.ext (hu.trans (fixed y))
  rwa [eq] at mem


end SawinTower

/-! The cost of imposing local conditions on a central elementary extension. -/
namespace SawinTower
open NumberField Module
open scoped NumberField

section
variable {G : Type} [Group G] [Finite G]

theorem central_normal {H : Subgroup G} (hc : H ≤ Subgroup.center G) : H.Normal := by
  constructor
  intro n hn g
  rw [Subgroup.mem_center_iff.mp (hc hn) g,mul_assoc,mul_inv_cancel,mul_one]
  exact hn

theorem card_join (H D : Subgroup G) [H.Normal] :
    Nat.card ↥(H ⊔ D) ≤ Nat.card H * Nat.card D := by
  let f : H × D → ↥(H ⊔ D) := fun x => ⟨x.1.val * x.2.val,
    Subgroup.mem_sup_of_normal_left.mpr ⟨_,x.1.property,_,x.2.property,rfl⟩⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_surjective f
  rintro ⟨x,hx⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  exact ⟨(⟨y,hy⟩,⟨z,hz⟩),rfl⟩

theorem collect (K : Subgroup G) (R : ℕ → G → Prop) (S : List ℕ)
    (choice : ∀ p ∈ S, ∃ g ∈ K, g ∈ Subgroup.center G ∧ g^2 = 1 ∧ R p g) :
    ∃ H : Subgroup G, H ≤ K ∧ H ≤ Subgroup.center G ∧ Nat.card H ≤ 2^S.length ∧
      ∀ p ∈ S, ∃ g ∈ H, R p g := by
  induction S with
  | nil => exact ⟨⊥,bot_le,bot_le,by simp [Subgroup.card_bot],by simp⟩
  | cons p S ih =>
    obtain ⟨H,hk,hc,size,good⟩ := ih fun q h => choice q (List.mem_cons_of_mem _ h)
    obtain ⟨g,gk,gc,ge,r⟩ := choice p (by simp)
    let : H.Normal := central_normal hc
    refine ⟨H ⊔ Subgroup.zpowers g, sup_le hk (Subgroup.zpowers_le.mpr gk),
      sup_le hc (Subgroup.zpowers_le.mpr gc), ?_, ?_⟩
    · rw [List.length_cons,pow_succ]
      refine (card_join _ _).trans (Nat.mul_le_mul size ?_)
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one ge)
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨g,(show Subgroup.zpowers g ≤ H ⊔ Subgroup.zpowers g from le_sup_right)
        (Subgroup.mem_zpowers g),r⟩
    obtain ⟨a,ha,ra⟩ := good q hq
    exact ⟨a,(show H ≤ H ⊔ Subgroup.zpowers g from le_sup_left) ha,ra⟩
end

variable {E J : Type} [Field E] [NumberField E] [Field J] [NumberField J]

theorem unique_prime (base : finrank ℚ E ≤ 2) {p : ℕ} (pr : p.Prime)
    (hi : ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ) :
    Subsingleton ((Ideal.span {(p:ℤ)}).primesOver (𝓞 E)) := by
  classical
  let I := Ideal.span {(p:ℤ)}
  have hp := Nat.prime_iff_prime_int.mp pr
  let : I.IsMaximal := ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (by simp [pr.ne_zero])
  let : I.IsPrime := (inferInstance : I.IsMaximal).isPrime
  let : Fintype (I.primesOver (𝓞 E)) := (Algebra.QuasiFinite.finite_primesOver I).fintype
  have mass := Ideal.sum_ramification_inertia_eq_finrank I (𝓞 E)
  rw [IsFractionRing.finrank_eq ℤ ℚ (𝓞 E) E] at base
  have le : (∑ _ : I.primesOver (𝓞 E), (2:ℕ)) ≤ finrank ℤ (𝓞 E) := by
    rw [← mass]
    apply Finset.sum_le_sum
    intro P _
    exact (hi _ P.property).trans (Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos P.val ℤ))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at le
  apply Fintype.card_le_one_iff_subsingleton.mp
  exact (show Fintype.card (I.primesOver (𝓞 E)) ≤ 1 by omega)

theorem transfer_residue [Algebra E J] [IsGalois E J] {p : ℕ}
    (uniq : Subsingleton ((Ideal.span {(p:ℤ)}).primesOver (𝓞 E)))
    (Q P : Ideal (𝓞 J)) [Q.IsPrime] [P.IsPrime]
    [Q.LiesOver (Ideal.span {(p:ℤ)})] [P.LiesOver (Ideal.span {(p:ℤ)})] :
    Q.inertiaDeg ℤ = P.inertiaDeg ℤ := by
  let B := Q.under (𝓞 E)
  let C := P.under (𝓞 E)
  let : Q.LiesOver B := ⟨rfl⟩
  let : P.LiesOver C := ⟨rfl⟩
  have eq : B = C := congrArg Subtype.val (uniq.elim
    ⟨B,inferInstance,Ideal.LiesOver.tower_bot Q B _⟩
    ⟨C,inferInstance,Ideal.LiesOver.tower_bot P C _⟩)
  let : P.LiesOver B := eq.symm ▸ (inferInstance : P.LiesOver C)
  let : MulSemiringAction Gal(J/E) (𝓞 J) := IsIntegralClosure.MulSemiringAction (𝓞 E) E J (𝓞 J)
  let := IsGaloisGroup.of_isFractionRing Gal(J/E) (𝓞 E) (𝓞 J) E J
  rw [Ideal.inertiaDeg_tower (R := ℤ) B Q, Ideal.inertiaDeg_tower (R := ℤ) B P,
    ← Ideal.inertiaDegIn_eq_inertiaDeg B Q Gal(J/E), ← Ideal.inertiaDegIn_eq_inertiaDeg B P Gal(J/E)]


end SawinTower

/-! Pass to a fixed field of bounded index, retaining the requested local conditions. -/
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]

theorem unramified_below (h : differentIdeal (𝓞 E) (𝓞 L) = ⊤) :
    differentIdeal (𝓞 E) (𝓞 F) = ⊤ := by
  let : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E F L (x:E))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 F) (𝓞 L)] at h
  apply (Ideal.map_eq_top_iff (algebraMap (𝓞 F) (𝓞 L)) (FaithfulSMul.algebraMap_injective _ _)
    (Algebra.IsIntegral.isIntegral (R := 𝓞 F))).mp
  exact top_unique (h.ge.trans Ideal.mul_le_right)

omit [Algebra E F] [IsScalarTower E F L] in
theorem rank_compare (sm : finrank E L < finrank F L) : finrank ℚ F < finrank ℚ E := by
  by_contra! le
  have h := (Nat.mul_le_mul_right (finrank E L) le).trans_lt
    (Nat.mul_lt_mul_of_pos_left sm (finrank_pos (R := ℚ) (M := F)))
  rw [Module.finrank_mul_finrank,Module.finrank_mul_finrank] at h
  exact lt_irrefl _ h

set_option maxHeartbeats 1600000 in
theorem sieve [IsGalois E L] [IsTotallyReal L] (base : finrank ℚ E ≤ 2)
    (S : List ℕ) (pr : ∀ p ∈ S, p.Prime)
    (inert : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ)
    (small : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), P.inertiaDeg ℤ ≤ 2)
    (pg : IsPGroup 2 Gal(L/E)) (unram : differentIdeal (𝓞 E) (𝓞 L) = ⊤)
    (central : ∀ σ : Gal(L/F), σ^2 = 1 ∧ σ.restrictScalars E ∈ Subgroup.center Gal(L/E))
    (large : 2^S.length < finrank F L) :
    ∃ (J : Type) (_ : Field J) (_ : NumberField J) (_ : IsTotallyReal J)
      (_ : Algebra E J) (_ : IsGalois E J) (_ : F →ₐ[E] J),
      finrank ℚ F < finrank ℚ J ∧ IsPGroup 2 Gal(J/E) ∧ differentIdeal (𝓞 E) (𝓞 J) = ⊤ ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 J), P.inertiaDeg ℤ ≤ 2 := by
  classical
  let : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
  let ρ := AlgEquiv.restrictScalarsHom E (S:=F) (A:=L)
  let R : ℕ → Gal(L/E) → Prop := fun p g =>
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p:ℤ)}) ∧
      ∃ (σ : Gal(L/F)) (n : ℕ), ρ σ = g ∧ 1 < n ∧ n ≤ p^2 ∧
        ∀ x : 𝓞 L, ∃ u : 𝓞 L, (u:L) = σ (x:L) ∧ u - x^n ∈ Q
  have choose : ∀ p ∈ S, ∃ g ∈ ρ.range, g ∈ Subgroup.center Gal(L/E) ∧ g^2 = 1 ∧ R p g := by
    intro p hp
    have pp := Nat.prime_iff_prime_int.mp (pr p hp)
    let : (Ideal.span {(p:ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime pp.ne_zero).mpr pp).isMaximal (by simp [(pr p hp).ne_zero])
    obtain ⟨Q,mQ,lQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) (Ideal.span {(p:ℤ)})
    obtain ⟨σ,n,pos,bnd,frob⟩ := frobenius_lift (pr p hp) Q (small p hp)
    exact ⟨ρ σ,⟨σ,rfl⟩,(central σ).2,by rw [← map_pow,(central σ).1,map_one],
      Q,mQ,lQ,σ,n,rfl,pos,bnd,frob⟩
  obtain ⟨H,le,hc,size,places⟩ := collect ρ.range R S choose
  let J := IntermediateField.fixedField H
  let : H.Normal := central_normal hc
  let : IsGalois E J := IsGalois.of_fixedField_normal_subgroup H
  let : NumberField J := NumberField.of_module_finite E J
  let : IsTotallyReal J := IsTotallyReal.of_algebra J L
  have fix (x : F) : algebraMap F L x ∈ J := by
    apply (IntermediateField.mem_fixedField_iff H _).mpr
    intro g hg
    obtain ⟨σ,rfl⟩ := le hg
    exact σ.commutes x
  let φ : F →ₐ[E] J := (IsScalarTower.toAlgHom E F L).codRestrict J.toSubalgebra fix
  have cmp : finrank J L < finrank F L := by
    rw [show finrank J L = Nat.card H from IntermediateField.finrank_fixedField_eq_card H]
    exact size.trans_lt large
  refine ⟨J,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,φ,
    rank_compare cmp,pg.of_surjective (AlgEquiv.restrictNormalHom J (F:=E) (K₁:=L))
      (AlgEquiv.restrictNormalHom_surjective L),unramified_below (F:=J) unram,?_⟩
  intro p hp P hP
  let : P.IsPrime := hP.1
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
  obtain ⟨g,hg,Q,mQ,lQ,σ,n,rfl,pos,bnd,frob⟩ := places p hp
  let B := Q.under (𝓞 J)
  let : Q.LiesOver B := ⟨rfl⟩
  let : B.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.tower_bot Q B _
  rw [transfer_residue (unique_prime base (pr p hp) (inert p hp)) P B]
  exact small_fixed_residue (J:=J) (pr p hp) Q σ pos bnd frob fun x =>
    (IntermediateField.mem_fixedField_iff H _).mp x.property _ hg


end SawinTower

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1.H3 := by
  intro E F L _ _ _ _ _ _ _ _ _ _ _ _
  exact SawinTower.sieve (E:=E) (F:=F) (L:=L)
