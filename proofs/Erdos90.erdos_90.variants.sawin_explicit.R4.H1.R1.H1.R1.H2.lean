import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1_H1_R1
import Mathlib

/-!
# Counting invariant square classes over a totally real base of degree at most two

Correct ideal parity downstairs, then cancel the class group and unit factors
by counting auxiliary twists. A lifted Frobenius bounds the two odd dyadic
digits, including at a ramified prime above two. Only elementary local
congruences, the unit theorem and finite ideal class groups are used.
-/
noncomputable section
namespace SawinGS
open Module
abbrev K := ZMod 2

def characters (G : Type) [Group G] : Submodule K (G → K) where
  carrier := {b | ∀ g h, b (g*h) = b g + b h}
  add_mem' := by
    intro b c hb hc x y
    simp only [Pi.add_apply,hb x y,hc x y]; ring
  zero_mem' := by intro x y; simp
  smul_mem' := by intro a b hb x y; simp only [Pi.smul_apply,hb x y,smul_add]

def hOne (G : Type) [Group G] := finrank K (characters G)

end SawinGS
end

/- A square root trivializes a cocycle when its conjugates differ by
the squares of the prescribed factors. -/
noncomputable section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

def paritySign (F : Type) [Field F] (a : K) : F := if a = 0 then 1 else -1

variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F]

theorem sign_map {A B : Type} [Field A] [Field B] (f : A →+* B) (a : K) :
    f (paritySign A a) = paritySign B a := by
  unfold paritySign
  split <;> simp

theorem sign_equation (x y z t : K)
    (h : paritySign L z = paritySign L x * paritySign L y * paritySign L t) :
    y - z + x = t := by
  have cases2 : ∀ a : K, a = 0 ∨ a = 1 := by decide
  have ne : (1:L) ≠ -1 := by
    intro he
    have : (2:L) = 0 := by linear_combination he
    exact two_ne_zero this
  rcases cases2 x with rfl|rfl <;> rcases cases2 y with rfl|rfl <;>
    rcases cases2 z with rfl|rfl <;> rcases cases2 t with rfl|rfl <;>
    first | decide | simp [paritySign,ne,Ne.symm ne] at h

theorem sign_exists {a b : L} (h : a^2 = b^2) : ∃ t : K, a = paritySign L t * b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ⟨0,by simp [paritySign,h]⟩
  · exact ⟨1,by simp [paritySign,h]⟩
end SawinTower
end

namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

def GoodRoot (y : F) : Prop :=
  (∀ φ : F →+* ℂ, 0 ≤ (φ y).re) ∧
  ∀ P : Ideal (𝓞 F), P.IsMaximal → ∃ (a b : 𝓞 F) (v : F),
    v^2*y = ((a^2 - 4*b : 𝓞 F) : F) ∧ a^2 - 4*b ∉ P

theorem residue_card {p : ℕ} (pr : p.Prime) (P : Ideal (𝓞 F)) [P.IsPrime] [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p:ℤ)})] :
    Nat.card (𝓞 F ⧸ P) = p ^ P.inertiaDeg ℤ := by
  have hp := Nat.prime_iff_prime_int.mp pr
  let : (Ideal.span {(p:ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal (by simp [pr.ne_zero])
  have card := Ideal.absNorm_eq_pow_inertiaDeg' P pr
  change Nat.card (𝓞 F ⧸ P) = p ^ (Ideal.span {(p:ℤ)}).inertiaDeg' P at card
  rwa [Ideal.inertiaDeg'_eq_inertiaDeg] at card

def DefectCount : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    (∀ x : E, GoodRoot (algebraMap E F x) → ∃ t : F, t^2 = algebraMap E F x) →
    ∀ (I : Type) [Finite I] (y : I → F), (∀ i, y i ≠ 0) →
    (∀ i (σ : Gal(F/E)), ∃ b : F, σ (y i) = b^2*y i) →
    2^(hOne Gal(F/E)+2) < Nat.card I →
    ∃ i j : I, i ≠ j ∧ ∃ a : E, a ≠ 0 ∧ GoodRoot (algebraMap E F a * (y i * y j))

theorem sign_square (x : K) : (paritySign F x)^2 = 1 := by
  unfold paritySign
  split <;> simp

end SawinTower

/- The square classes of the ground field that become squares upstairs
are detected by ordinary quadratic characters. No reciprocity theorem is used. -/
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [IsGalois E F]

theorem good_remove_square [IsTotallyReal F] {y z : F} (nz : z ≠ 0) (h : GoodRoot (y*z^2)) : GoodRoot y := by
  constructor
  · intro f
    have real (x : F) (hr : IsTotallyReal F) : (f x).im = 0 :=
      Complex.conj_eq_iff_im.mp (RingHom.congr_fun
        (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal f)) x)
    have h0 := h.1 f
    rw [map_mul,map_pow,sq,Complex.mul_re,Complex.mul_re,Complex.mul_im] at h0
    have im := real z inferInstance
    have re : (f z).re ≠ 0 := by
      intro he
      apply nz
      apply f.injective
      rw [map_zero]
      exact Complex.ext he im
    simp only [im,mul_zero,zero_mul,add_zero,sub_zero] at h0
    exact nonneg_of_mul_nonneg_left h0 (mul_self_pos.mpr re)
  intro P m
  obtain ⟨a,b,v,hv,good⟩ := h.2 P m
  exact ⟨a,b,v*z,by rw [← hv]; ring,good⟩

theorem root_char (x : E) (z : F) (nz : z ≠ 0) (hz : z^2 = algebraMap E F x) :
    ∃ χ : characters Gal(F/E), ∀ σ : Gal(F/E), σ z = paritySign F (χ.val σ) * z := by
  have e (σ : Gal(F/E)) : ∃ t : K, σ z = paritySign F t * z := by
    apply sign_exists
    rw [← map_pow,hz,σ.commutes]
  choose a ha using e
  refine ⟨⟨a,?_⟩,ha⟩
  intro σ τ
  have eq : paritySign F (a (σ*τ)) = paritySign F (a σ) * paritySign F (a τ) * paritySign F 0 := by
    apply mul_right_cancel₀ nz
    rw [← ha,AlgEquiv.mul_apply,ha τ,map_mul,
      show σ (paritySign F (a τ)) = _ from sign_map σ.toRingEquiv.toRingHom (a τ),ha σ,
      show paritySign F 0 = (1:F) by simp [paritySign]]
    ring
  have h := sign_equation _ _ _ _ eq
  linear_combination -h

theorem same_char {x y t : E} (nt : t ≠ 0) {z w : F}
    (hz : z^2 = algebraMap E F (x*t)) (hw : w^2 = algebraMap E F (y*t))
    (χ : characters Gal(F/E)) (az : ∀ σ : Gal(F/E), σ z = paritySign F (χ.val σ) * z)
    (aw : ∀ σ : Gal(F/E), σ w = paritySign F (χ.val σ) * w) :
    ∃ u : E, u^2 = x*y := by
  have fixed : ∀ σ : Gal(F/E), σ (z*w) = z*w := by
    intro σ
    rw [map_mul,az,aw,mul_mul_mul_comm,← sq,sign_square,one_mul]
  obtain ⟨v,hv⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=E) _).mpr fixed
  have h : v^2 = x*y*t^2 := by
    apply (algebraMap E F).injective
    rw [map_pow,hv,mul_pow,hz,hw,← map_mul]
    congr 1
    ring
  exact ⟨v/t, by rw [div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero _ nt)]⟩

theorem char_card (G : Type) [Group G] [Finite G] : Nat.card (characters G) = 2^hOne G := by
  rw [Module.natCard_eq_pow_finrank (K:=K),Nat.card_eq_fintype_card,ZMod.card]
  rfl


end SawinTower

/- Bound the multiplicity in a local square-class count with auxiliary
ground-field twists. Every collision at the same index gives an ordinary
quadratic character. Distinct twists give distinct characters. -/
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra E F] [IsGalois E F] [IsTotallyReal F]

theorem twist_bound {I T D : Type} [Finite I] [Finite T] [Finite D]
    (y : I → F) (ny : ∀ i, y i ≠ 0)
    (full : ∀ x : E, GoodRoot (algebraMap E F x) → ∃ t : F, t^2 = algebraMap E F x)
    (bad : ∀ i j : I, i ≠ j → ∀ a : E, a ≠ 0 → ¬ GoodRoot (algebraMap E F a * (y i * y j)))
    (a : I × T → E) (nz : ∀ x, a x ≠ 0)
    (sep : ∀ i t s, (∃ u : E, u^2 = a (i,t)*a (i,s)) → t = s)
    (code : I × T → D)
    (good : ∀ x z, code x = code z →
      GoodRoot (algebraMap E F (a x*a z) * (y x.1 * y z.1))) :
    Nat.card I * Nat.card T ≤ Nat.card D * 2^hOne Gal(F/E) := by
  classical
  have same (x z : I × T) (h : code x = code z) : x.1 = z.1 := by
    by_contra ne
    exact bad _ _ ne _ (mul_ne_zero (nz x) (nz z)) (good x z h)
  have ref (d : Set.range code) : ∃ x, code x = d.val := d.property
  choose r hr using ref
  let s := fun x => r ⟨code x,x,rfl⟩
  have eq (x : I × T) : code x = code (s x) := (hr ⟨code x,x,rfl⟩).symm
  have root (x : I × T) : ∃ z : F, z^2 = algebraMap E F (a x * a (s x)) := by
    apply full
    apply good_remove_square (ny x.1)
    have h := good x (s x) (eq x)
    rwa [← same x _ (eq x),← sq] at h
  choose z hz using root
  have nn (x : I × T) : z x ≠ 0 := by
    intro e
    have h := hz x
    rw [e,zero_pow (by decide)] at h
    exact (mul_ne_zero (nz x) (nz (s x))) ((map_eq_zero_iff _ (algebraMap E F).injective).mp h.symm)
  choose χ hχ using fun x => root_char _ _ (nn x) (hz x)
  let f : I × T → D × characters Gal(F/E) := fun x => (code x,χ x)
  have inj : Function.Injective f := by
    rintro ⟨i,t⟩ ⟨j,u⟩ e
    have c : code (i,t) = code (j,u) := congrArg Prod.fst e
    have h : i = j := same _ _ c
    subst j
    have d : χ (i,t) = χ (i,u) := congrArg Prod.snd e
    have rfls : s (i,t) = s (i,u) := congrArg r (Subtype.ext c : (⟨code (i,t),(i,t),rfl⟩ : Set.range code) =
      ⟨code (i,u),(i,u),rfl⟩)
    have ht := hz (i,t)
    rw [rfls] at ht
    have ch := hχ (i,t)
    rw [d] at ch
    exact Prod.ext rfl (sep i t u (same_char (nz _) ht (hz (i,u)) _ ch (hχ (i,u))))
  simpa only [Nat.card_prod,char_card] using Nat.card_le_card_of_injective f inj


end SawinTower

/- Explicitly many unit square classes using Dirichlet's theorem.
The independent sign is detected by any real embedding. -/
noncomputable section
namespace SawinTower
open NumberField Module NumberField.Units NumberField.InfinitePlace
open scoped NumberField
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]

theorem real_place_card : Fintype.card (InfinitePlace E) = finrank ℚ E := by
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces,← card_add_two_mul_card_eq_rank,
    IsTotallyReal.nrComplexPlaces_eq_zero]

abbrev UnitIndex := Bool × (Fin (NumberField.Units.rank E) → Bool)

theorem unit_index_size : Nat.card (UnitIndex E) = 2^finrank ℚ E := by
  have h : NumberField.Units.rank E + 1 = finrank ℚ E := by
    unfold NumberField.Units.rank
    rw [real_place_card]
    exact Nat.sub_add_cancel finrank_pos
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    ← pow_succ',h]

def signUnit (s : Bool) : (𝓞 E)ˣ := if s then -1 else 1

theorem sign_torsion (s : Bool) : signUnit E s ∈ torsion E := by
  cases s
  · exact (torsion E).one_mem
  change (-1 : (𝓞 E)ˣ) ∈ torsion E
  rw [torsion,CommGroup.mem_torsion,isOfFinOrder_iff_pow_eq_one]
  exact ⟨2,by decide,by simp⟩

def unitRep (x : UnitIndex E) : (𝓞 E)ˣ :=
  signUnit E x.1 * ∏ j, (fundSystem E j) ^ (x.2 j).toInt

theorem unitRep_distinct (x y : UnitIndex E) (u : (𝓞 E)ˣ)
    (eq : u^2 = unitRep E x * unitRep E y) : x = y := by
  obtain ⟨⟨ζ,f⟩,hu,_⟩ := exist_unique_eq_mul_prod E u
  let p : Fin (NumberField.Units.rank E) → ℤ := fun j => (x.2 j).toInt + (y.2 j).toInt
  have e₁ : u^2 = (signUnit E x.1 * signUnit E y.1) * ∏ j, (fundSystem E j) ^ (p j) := by
    rw [eq,unitRep,unitRep,mul_mul_mul_comm,← Finset.prod_mul_distrib]
    simp only [p,zpow_add]
  have e₂ : u^2 = ζ.val^2 * ∏ j, (fundSystem E j) ^ (f j + f j) := by
    rw [hu,mul_pow,sq (∏ _, _),← Finset.prod_mul_distrib]
    simp only [zpow_add]
  have ex := (fun_eq_repr E ((torsion E).mul_mem (sign_torsion E x.1) (sign_torsion E y.1)) e₁).trans
    (fun_eq_repr E ((torsion E).pow_mem ζ.property 2) e₂).symm
  have ef : x.2 = y.2 := by
    funext j
    have he : (x.2 j).toInt + (y.2 j).toInt = f j + f j := congrFun ex j
    cases hx : x.2 j <;> cases hy : y.2 j <;> simp [hx,hy] at he ⊢ <;> omega
  refine Prod.ext ?_ ef
  have es : signUnit E x.1 * signUnit E y.1 = ζ.val^2 := by
    rw [ex] at e₁
    exact mul_right_cancel (e₁.symm.trans e₂)
  have ne : ζ.val^2 ≠ -1 := by
    intro h
    let g := embedding_of_isReal (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace E)))
    have h' : ((ζ.val : E)^2) = (-1:E) := by
      rw [← NumberField.Units.coe_pow,h]; rfl
    have q := congrArg g h'
    rw [map_pow,map_neg,map_one] at q
    nlinarith [sq_nonneg (g (ζ.val:E))]
  cases hx : x.1 <;> cases hy : y.1 <;> simp [signUnit,hx,hy] at es ⊢ <;> exact (ne es.symm).elim


end SawinTower
end

/- Combine 2-torsion in the ideal class group with the unit square classes.
The auxiliary factors are integral and generate squares of integral ideals. -/
noncomputable section
namespace SawinTower
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors

variable {E : Type} [Field E] [NumberField E]

theorem ideal_square_inj {I J : Ideal (𝓞 E)} (eq : I^2 = J^2) : I = J := by
  classical
  by_cases hi : I = 0
  · rw [hi,zero_pow (by decide)] at eq
    exact hi.trans (eq_zero_of_pow_eq_zero eq.symm).symm
  have hj : J ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at eq
    exact hi (eq_zero_of_pow_eq_zero eq)
  have e := congrArg normalizedFactors eq
  rw [normalizedFactors_pow,normalizedFactors_pow] at e
  have f : normalizedFactors I = normalizedFactors J := by
    ext p
    have d := congrArg (Multiset.count p) e
    simp only [Multiset.count_nsmul] at d
    omega
  exact (prod_normalizedFactors_eq_self hi).symm.trans
    ((congrArg Multiset.prod f).trans (prod_normalizedFactors_eq_self hj))

theorem principal_rep (I : (Ideal (𝓞 E))⁰) (h : ClassGroup.mk0 I = 1) :
    ∃ a : 𝓞 E, a ≠ 0 ∧ Ideal.span {a} = I.val := by
  let : I.val.IsPrincipal := (ClassGroup.mk0_eq_one_iff I.property).mp h
  obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal I.val
  refine ⟨a,?_,ha.symm⟩
  intro e
  exact nonZeroDivisors.ne_zero I.property (ha.trans (Ideal.span_singleton_eq_bot.mpr e))

def ClTwo (E : Type) [Field E] [NumberField E] :=
  (powMonoidHom 2 : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E)).ker

theorem square_ideal_generators (E : Type) [Field E] [NumberField E] :
    ∃ (I : ClTwo E → (Ideal (𝓞 E))⁰) (a : ClTwo E → 𝓞 E),
    ∀ c, ClassGroup.mk0 (I c) = c.val ∧ a c ≠ 0 ∧ Ideal.span {a c} = (I c).val^2 := by
  choose I hI using fun c : ClTwo E => ClassGroup.mk0_surjective c.val
  have h (c : ClTwo E) : ClassGroup.mk0 ((I c)^2) = 1 := by rw [map_pow,hI]; exact c.property
  choose a na ea using fun c => principal_rep _ (h c)
  exact ⟨I,a,fun c => ⟨hI c,na c,ea c⟩⟩

theorem int_of_square {x : E} (u : 𝓞 E) (h : x^2 = (u:E)) :
    ∃ z : 𝓞 E, z^2 = u := by
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (n:=2) (by decide) (by rw [h]; exact u.property)
  exact ⟨⟨x,hi⟩,Subtype.ext h⟩

theorem unit_of_square {x : E} (u : (𝓞 E)ˣ) (h : x^2 = (u:E)) :
    ∃ z : (𝓞 E)ˣ, z^2 = u := by
  obtain ⟨z,hz⟩ := int_of_square u.val h
  have unit : IsUnit z := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (hz.symm ▸ u.isUnit)
  exact ⟨unit.unit,Units.ext hz⟩

theorem equal_class {I J : (Ideal (𝓞 E))⁰} {a b : 𝓞 E}
    (ha : Ideal.span {a} = I.val^2) (hb : Ideal.span {b} = J.val^2)
    (u v : (𝓞 E)ˣ) (z : E) (h : z^2 = ((a * u.val * (b * v.val) : 𝓞 E) : E)) :
    ClassGroup.mk0 I * ClassGroup.mk0 J = 1 := by
  obtain ⟨t,ht⟩ := int_of_square _ h
  have eq : Ideal.span {t} = (I * J).val := by
    apply ideal_square_inj
    change Ideal.span {t} ^ 2 = (I.val * J.val)^2
    rw [Ideal.span_singleton_pow,ht,← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr u.isUnit,Ideal.span_singleton_eq_top.mpr v.isUnit,
      Ideal.mul_top,Ideal.mul_top,ha,hb,mul_pow]
  rw [← map_mul]
  exact (ClassGroup.mk0_eq_one_iff (I*J).property).mpr ⟨⟨t,eq.symm⟩⟩


end SawinTower
end

/- Families of everywhere-even twists. Their class-group factor cancels
the ideal obstruction before the dyadic and archimedean count. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]

abbrev TwistIndex := ↥(ClTwo E) × UnitIndex E

theorem twist_index_size :
    Nat.card (TwistIndex E) = Nat.card (ClTwo E) * 2^finrank ℚ E := by
  rw [Nat.card_prod,unit_index_size]

theorem twist_family :
    ∃ a : TwistIndex E → 𝓞 E,
      (∀ t, a t ≠ 0) ∧ (∀ t, ∃ I : Ideal (𝓞 E), Ideal.span {a t} = I^2) ∧
      ∀ t s, (∃ z : E, z^2 = (a t:E) * (a s:E)) → t = s := by
  obtain ⟨I,b,h⟩ := square_ideal_generators E
  let a (t : TwistIndex E) := b t.1 * (unitRep E t.2).val
  refine ⟨a,fun t => mul_ne_zero (h t.1).2.1 (unitRep E t.2).ne_zero,?_,?_⟩
  · intro t
    refine ⟨(I t.1).val,?_⟩
    unfold a
    rw [← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr (unitRep E t.2).isUnit,Ideal.mul_top,(h t.1).2.2]
  rintro ⟨c,x⟩ ⟨d,y⟩ ⟨z,hz⟩
  have e := equal_class (h c).2.2 (h d).2.2 (unitRep E x) (unitRep E y) z hz
  rw [(h c).1,(h d).1] at e
  have cd : c = d := by
    apply Subtype.ext
    apply mul_left_cancel (a := c.val)
    rw [e,← sq]
    exact c.property
  subst d
  have ne : (b c : E) ≠ 0 := fun he => (h c).2.1 (Subtype.ext he)
  have unit : (z/(b c:E))^2 = ((unitRep E x * unitRep E y : (𝓞 E)ˣ) : E) := by
    rw [div_pow,hz]
    change ((b c:E) * (unitRep E x:E) * ((b c:E) * (unitRep E y:E))) / (b c:E)^2 =
      (unitRep E x:E) * (unitRep E y:E)
    field_simp
  obtain ⟨u,hu⟩ := unit_of_square _ unit
  exact Prod.ext rfl (unitRep_distinct E x y u hu)

theorem class_cancel :
    Nat.card (ClassGroup (𝓞 E) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E)).range) =
      Nat.card (ClTwo E) := by
  let f := (powMonoidHom 2 : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E))
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,mul_comm] at h
  have e := Subgroup.card_eq_card_quotient_mul_card_subgroup f.range
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (e.symm.trans h)



end SawinTower
end

/- Ideal parity over an unramified extension. A product of primes
downstairs has exponent one at exactly the primes lying over the support. -/
noncomputable section
namespace SawinTower
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

open Classical in
def ordI (P I : Ideal (𝓞 F)) := (normalizedFactors I).count P

theorem ordI_mul (P : Ideal (𝓞 F)) {I J : Ideal (𝓞 F)} (hi : I ≠ 0) (hj : J ≠ 0) :
    ordI P (I*J) = ordI P I + ordI P J := by
  unfold ordI
  rw [normalizedFactors_mul hi hj,Multiset.count_add]

theorem ordI_sq (P I : Ideal (𝓞 F)) : ordI P (I^2) = 2 * ordI P I := by
  unfold ordI
  rw [normalizedFactors_pow,Multiset.count_nsmul]

theorem ordI_mult {P I : Ideal (𝓞 F)} (pr : Prime P) (ne : I ≠ 0) :
    ordI P I = multiplicity P I := by
  classical
  rw [multiplicity_eq_count_normalizedFactors pr.irreducible ne,normalize_eq]
  rfl

open Classical in
theorem ordI_map_prime (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {P : Ideal (𝓞 F)} (pr : Prime P) {p : Ideal (𝓞 E)} (hp : Prime p) :
    ordI P (p.map (algebraMap (𝓞 E) (𝓞 F))) = if P.under (𝓞 E) = p then 1 else 0 := by
  classical
  let : P.IsPrime := Ideal.isPrime_of_prime pr
  split
  · next he =>
    let : P.LiesOver p := ⟨he.symm⟩
    exact (Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P
      (Ideal.map_ne_bot_of_ne_bot hp.ne_zero)).symm.trans (local_index_one ur P)
  · next he =>
    apply Multiset.count_eq_zero.mpr
    intro h
    have le := Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors h))
    exact he (((Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero).eq_of_le
      (inferInstance : (P.under (𝓞 E)).IsPrime).ne_top le).symm

open Classical in
theorem ordI_map_prod (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {P : Ideal (𝓞 F)} (pr : Prime P) (S : Finset (Ideal (𝓞 E))) (hp : ∀ p ∈ S, Prime p) :
    ordI P ((∏ p ∈ S, p).map (algebraMap (𝓞 E) (𝓞 F))) =
      if P.under (𝓞 E) ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top, ← Ideal.one_eq_top]; simp only [ordI, normalizedFactors_one, Multiset.count_zero, Finset.notMem_empty, if_false]
  | @insert p S hn ih =>
    have h := hp p (Finset.mem_insert_self _ _)
    have ps : ∀ q ∈ S, Prime q := fun q hq => hp _ (Finset.mem_insert_of_mem hq)
    have ns : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (ps q hq).ne_zero
    rw [Finset.prod_insert hn,Ideal.map_mul,ordI_mul _ (Ideal.map_ne_bot_of_ne_bot h.ne_zero)
      (Ideal.map_ne_bot_of_ne_bot ns),ordI_map_prime ur pr h,ih ps]
    by_cases he : P.under (𝓞 E) = p
    · simp [he,hn]
    simp [he]


end SawinTower
end

noncomputable section
namespace SawinTower
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem span_nz {a : 𝓞 F} (h : a ≠ 0) : Ideal.span {a} ≠ (0 : Ideal (𝓞 F)) :=
  mt Ideal.span_singleton_eq_bot.mp h

def InvSq (E : Type) [Field E] [Algebra E F] (x : F) :=
  ∀ σ : Gal(F/E), ∃ b : F, σ x = b^2*x

theorem ordI_conj [IsGalois E F] {x : 𝓞 F} (nx : x ≠ 0) (inv : InvSq E (x:F))
    {P Q : Ideal (𝓞 F)} (pr : Prime P) (qr : Prime Q)
    (eq : P.under (𝓞 E) = Q.under (𝓞 E)) :
    ordI P (Ideal.span {x}) % 2 = ordI Q (Ideal.span {x}) % 2 := by
  classical
  let : P.IsPrime := Ideal.isPrime_of_prime pr
  let : Q.IsPrime := Ideal.isPrime_of_prime qr
  let : Q.LiesOver (P.under (𝓞 E)) := ⟨eq⟩
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (P.under (𝓞 E)) P Q Gal(F/E)
  have ns : σ • x ≠ 0 := (smul_ne_zero_iff_ne σ).mpr nx
  have e : ordI P (Ideal.span {x}) = ordI Q (Ideal.span {σ • x}) := by
    rw [ordI_mult pr (span_nz nx), ordI_mult qr (span_nz ns),← hσ]
    have hs : Ideal.span {σ • x} = σ • Ideal.span {x} := by
      rw [Ideal.pointwise_smul_def,Ideal.map_span,Set.image_singleton]; rfl
    rw [hs]
    exact (multiplicity_map_eq (MulSemiringAction.toRingAut Gal(F/E) (Ideal (𝓞 F)) σ)
      (a:=P) (b:=Ideal.span {x})).symm
  obtain ⟨b,hb⟩ := inv σ
  obtain ⟨a,ha⟩ := int_of_square (σ • x * x) (x:=b*(x:F)) (by
    change _ = ((σ • x : 𝓞 F) : F) * (x:F)
    rw [show ((σ • x : 𝓞 F) : F) = σ (x:F) from algebraMap_galRestrict_apply (𝓞 E) σ x,hb]; ring)
  have m := ordI_mul Q (span_nz ns) (span_nz nx)
  rw [Ideal.span_singleton_mul_span_singleton,← ha,← Ideal.span_singleton_pow,ordI_sq] at m
  omega



theorem parity_support [IsGalois E F] (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {x : 𝓞 F} (nx : x ≠ 0) (inv : InvSq E (x:F)) :
    ∃ J : (Ideal (𝓞 E))⁰, ∀ P : Ideal (𝓞 F), Prime P →
      ordI P (J.val.map (algebraMap (𝓞 E) (𝓞 F))) % 2 = ordI P (Ideal.span {x}) % 2 := by
  classical
  let I : Ideal (𝓞 F) := Ideal.span {x}
  let T := (normalizedFactors I).toFinset.filter fun P => ordI P I % 2 = 1
  let S := T.image (Ideal.under (𝓞 E))
  have tp : ∀ P ∈ T, Prime P := fun _ h =>
    prime_of_normalized_factor _ (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h).1)
  have sp : ∀ p ∈ S, Prime p := by
    intro p hp
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hp
    let : P.IsPrime := Ideal.isPrime_of_prime (tp P hP)
    exact Ideal.prime_of_isPrime (Ideal.under_ne_bot (𝓞 E) (tp P hP).ne_zero) inferInstance
  have nz := Finset.prod_ne_zero_iff.mpr (fun p hp => (sp p hp).ne_zero)
  refine ⟨⟨∏ p ∈ S, p,mem_nonZeroDivisors_of_ne_zero nz⟩, fun P pr => ?_⟩
  change ordI P ((∏ p ∈ S, p).map _) % 2 = ordI P I % 2
  rw [ordI_map_prod ur pr S sp]
  split
  · next h =>
    obtain ⟨Q,hq,eq⟩ := Finset.mem_image.mp h
    exact ((Finset.mem_filter.mp hq).2.symm.trans (ordI_conj nx inv (tp Q hq) pr eq))
  · next h =>
    by_contra bad
    have odd : ordI P I % 2 = 1 := by omega
    apply h
    apply Finset.mem_image_of_mem
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
      (show 0 < ordI P I by omega)),odd⟩


end SawinTower
end

/- Remove ideal parity using a representative of the ideal class modulo squares. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

abbrev ClassCode (E : Type) [Field E] [NumberField E] :=
  ClassGroup (𝓞 E) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E)).range

def classCode (I : (Ideal (𝓞 E))⁰) : ClassCode E :=
  QuotientGroup.mk (ClassGroup.mk0 I)

theorem correct_class {I J : (Ideal (𝓞 E))⁰} (e : classCode I = classCode J) :
    ∃ (u : 𝓞 E) (B : (Ideal (𝓞 E))⁰), u ≠ 0 ∧ Ideal.span {u} = I.val * J.val * B.val^2 := by
  obtain ⟨c,hc⟩ := QuotientGroup.eq.mp e
  change c^2 = (ClassGroup.mk0 I)⁻¹ * ClassGroup.mk0 J at hc
  obtain ⟨B,hb⟩ := ClassGroup.mk0_surjective (c * (ClassGroup.mk0 J)⁻¹)
  have one : ClassGroup.mk0 (I*J*B^2) = 1 := by
    rw [map_mul,map_mul,map_pow,hb,mul_pow,hc]
    rw [mul_mul_mul_comm (ClassGroup.mk0 I) (ClassGroup.mk0 J),← mul_assoc,
      mul_inv_cancel_left,← sq,inv_pow,mul_inv_cancel]
  obtain ⟨u,nu,hu⟩ := principal_rep _ one
  exact ⟨u,B,nu,hu⟩

def EvenIdeal (x : 𝓞 F) := ∀ P : Ideal (𝓞 F), Prime P → ordI P (Ideal.span {x}) % 2 = 0

theorem corrected_even {x y : 𝓞 F} (nx : x ≠ 0) (ny : y ≠ 0)
    {I J : (Ideal (𝓞 E))⁰}
    (hx : ∀ P : Ideal (𝓞 F), Prime P →
      ordI P (I.val.map (algebraMap (𝓞 E) (𝓞 F))) % 2 = ordI P (Ideal.span {x}) % 2)
    (hy : ∀ P : Ideal (𝓞 F), Prime P →
      ordI P (J.val.map (algebraMap (𝓞 E) (𝓞 F))) % 2 = ordI P (Ideal.span {y}) % 2)
    (e : classCode I = classCode J) :
    ∃ u : 𝓞 E, u ≠ 0 ∧ EvenIdeal (x*y*algebraMap (𝓞 E) (𝓞 F) u) := by
  obtain ⟨u,B,nu,hu⟩ := correct_class e
  refine ⟨u,nu,fun P pr => ?_⟩
  let f := algebraMap (𝓞 E) (𝓞 F)
  have nz (A : (Ideal (𝓞 E))⁰) : A.val.map f ≠ 0 :=
    Ideal.map_ne_bot_of_ne_bot (nonZeroDivisors.ne_zero A.property)
  have m : Ideal.span {f u} = I.val.map f * J.val.map f * (B.val.map f)^2 := by
    rw [← Set.image_singleton,← Ideal.map_span,hu,Ideal.map_mul,Ideal.map_mul,Ideal.map_pow]
  have p := hx P pr
  have q := hy P pr
  rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,m,
    ordI_mul _ (mul_ne_zero (span_nz nx) (span_nz ny))
      (mul_ne_zero (mul_ne_zero (nz I) (nz J)) (pow_ne_zero _ (nz B))),
    ordI_mul _ (span_nz nx) (span_nz ny),ordI_mul _ (mul_ne_zero (nz I) (nz J)) (pow_ne_zero _ (nz B)),
    ordI_mul _ (nz I) (nz J),ordI_sq]
  unfold f
  omega


end SawinTower
end

/- Clear denominators by squares and incorporate auxiliary twists. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem InvSq.mul {x y : F} (hx : InvSq E x) (hy : InvSq E y) : InvSq E (x*y) := by
  intro σ
  obtain ⟨u,hu⟩ := hx σ
  obtain ⟨v,hv⟩ := hy σ
  exact ⟨u*v,by rw [map_mul,hu,hv]; ring⟩

theorem inv_map (u : 𝓞 E) : InvSq E ((algebraMap (𝓞 E) (𝓞 F) u : 𝓞 F) : F) :=
  fun σ => ⟨1,by rw [one_pow,one_mul]; exact σ.commutes (u:E)⟩

theorem inv_scale {x : F} (hx : InvSq E x) {d : F} (hd : d ≠ 0) : InvSq E (d^2*x) := by
  apply InvSq.mul _ hx
  intro σ
  exact ⟨σ d / d, by rw [map_pow,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hd)]⟩

theorem clear_sq {x : F} (nx : x ≠ 0) (hx : InvSq E x) :
    ∃ (z : 𝓞 F) (d : F), z ≠ 0 ∧ d ≠ 0 ∧ (z:F) = d^2*x ∧ InvSq E (z:F) := by
  obtain ⟨a,b,hb,eq⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have nb : (b:F) ≠ 0 := fun e => nonZeroDivisors.ne_zero hb (Subtype.ext e)
  have e : ((a*b : 𝓞 F) : F) = (b:F)^2*x := by
    change (a:F) * (b:F) = _
    change (a:F) / (b:F) = x at eq
    rw [← eq]; field_simp
  refine ⟨a*b,b,?_,nb,e,by rw [e]; exact inv_scale hx nb⟩
  intro h
  rw [h] at e
  exact (mul_ne_zero (pow_ne_zero 2 nb) nx) e.symm

theorem even_twist {x : 𝓞 F} (nx : x ≠ 0) (hx : EvenIdeal x)
    {a : 𝓞 E} (na : a ≠ 0) (sq : ∃ I : Ideal (𝓞 E), Ideal.span {a} = I^2) :
    EvenIdeal (x*algebraMap (𝓞 E) (𝓞 F) a) := by
  obtain ⟨I,hI⟩ := sq
  let f := algebraMap (𝓞 E) (𝓞 F)
  have ne : f a ≠ 0 := (map_ne_zero_iff f (FaithfulSMul.algebraMap_injective _ _)).mpr na
  have m : Ideal.span {f a} = (I.map f)^2 := by
    rw [← Set.image_singleton,← Ideal.map_span,hI,Ideal.map_pow]
  intro P pr
  have h := hx P pr
  rw [← Ideal.span_singleton_mul_span_singleton,ordI_mul _ (span_nz nx) (span_nz ne),m,ordI_sq]
  omega



end SawinTower
end

/- Reduce the square-class estimate to local tests on integral elements
whose principal ideals have even exponents everywhere. -/
noncomputable section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField nonZeroDivisors

def EvenCode : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ (X : Type) [Finite X] (y : X → 𝓞 F), (∀ i, y i ≠ 0) →
    (∀ i, InvSq E (y i:F)) → (∀ i, EvenIdeal (y i)) →
    ∃ code : X → Fin (2^(finrank ℚ E + finrank ℚ E)),
      ∀ i j, code i = code j → GoodRoot ((y i:F) * (y j:F))

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem ref_choice {X D : Type} (c : X → D) :
    ∃ r : X → X, (∀ x, c x = c (r x)) ∧ ∀ x y, c x = c y → r x = r y := by
  have rep (d : Set.range c) : ∃ x, c x = d.val := d.property
  choose s hs using rep
  exact ⟨fun x => s ⟨c x,x,rfl⟩,fun x => (hs ⟨c x,x,rfl⟩).symm,
    fun x y h => congrArg s (Subtype.ext h)⟩

theorem cancel_card (E : Type) [Field E] [NumberField E] [IsTotallyReal E]
    (n h : ℕ) (base : finrank ℚ E ≤ 2)
    (bound : n * Nat.card (TwistIndex E) ≤
      Nat.card (ClassCode E × Fin (2^(finrank ℚ E + finrank ℚ E))) * 2^h) :
    n ≤ 2^(h+2) := by
  rw [twist_index_size,Nat.card_prod,Nat.card_fin,class_cancel,pow_add] at bound
  have pos : 0 < Nat.card (ClTwo E) * 2^finrank ℚ E := Nat.mul_pos Nat.card_pos (by positivity)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_left base h))
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [pow_add]
  exact bound.trans_eq (by ring)

set_option maxHeartbeats 1200000 in
theorem defect_of_even (localTest : EvenCode) : DefectCount := by
  classical
  intro E F _ _ _ _ _ _ _ _ base pg ur full I _ y ny inv big
  by_contra! bad
  choose z d nz nd ez iz using fun i => clear_sq (ny i) (show InvSq E (y i) from inv i)
  choose J hJ using fun i => parity_support ur (nz i) (iz i)
  let c := fun i => classCode (J i)
  obtain ⟨r,hr,same⟩ := ref_choice c
  choose u nu even using fun i => corrected_even (nz i) (nz (r i)) (hJ i) (hJ (r i)) (hr i)
  obtain ⟨a,na,sa,sep⟩ := twist_family E
  let f := algebraMap (𝓞 E) (𝓞 F)
  have nn {t : 𝓞 E} (nt : t ≠ 0) : f t ≠ 0 :=
    (map_ne_zero_iff f (FaithfulSMul.algebraMap_injective _ _)).mpr nt
  let w (i : I) := z i * z (r i) * f (u i)
  have nw (i : I) : w i ≠ 0 := mul_ne_zero (mul_ne_zero (nz _) (nz _)) (nn (nu _))
  let X := I × TwistIndex E
  let b (x : X) := w x.1 * f (a x.2)
  have nb (x : X) : b x ≠ 0 := mul_ne_zero (nw _) (nn (na _))
  have ib (x : X) : InvSq E (b x:F) :=
    (((iz x.1).mul (iz (r x.1))).mul (inv_map (u x.1))).mul (inv_map (a x.2))
  have eb (x : X) : EvenIdeal (b x) := even_twist (nw _) (even x.1) (na _) (sa _)
  obtain ⟨k,hk⟩ := localTest E F base pg ur X b nb ib eb
  let t (x : X) := (u x.1:E) * (a x.2:E)
  have nt (x : X) : t x ≠ 0 := mul_ne_zero (fun h => nu _ (Subtype.ext h)) (fun h => na _ (Subtype.ext h))
  have eq (x : X) : (b x:F) = d x.1 ^ 2 * y x.1 * (z (r x.1):F) * algebraMap E F (t x) := by
    unfold t
    rw [map_mul,← ez]
    change (z x.1:F) * (z (r x.1):F) * algebraMap E F (u x.1:E) * algebraMap E F (a x.2:E) = _
    ring
  apply Nat.not_le_of_lt big
  apply cancel_card E _ _ base
  refine twist_bound y ny full bad t nt ?_ (fun x => (c x.1,k x)) ?_
  · rintro i s v ⟨l,hl⟩
    apply sep s v
    have ne : (u i:E) ≠ 0 := fun e => nu _ (Subtype.ext e)
    change l^2 = (u i:E) * (a s:E) * ((u i:E) * (a v:E)) at hl
    exact ⟨l/(u i:E), by rw [div_pow,hl]; field_simp⟩
  intro x v h
  have e := same x.1 v.1 (congrArg Prod.fst h)
  have hv := hk x v (congrArg Prod.snd h)
  have n : (z (r v.1):F) ≠ 0 := fun p => nz _ (Subtype.ext p)
  apply good_remove_square (mul_ne_zero (mul_ne_zero (nd x.1) (nd v.1)) n)
  rw [eq,eq,e] at hv
  convert hv using 1
  rw [map_mul]
  ring


end SawinTower
end

/- Control all real signs with one bit per embedding downstairs. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F] [IsTotallyReal F]

theorem real_mul (φ : F →+* ℂ) (x y : F) : (φ (x*y)).re = (φ x).re * (φ y).re := by
  have h : (φ x).im = 0 := Complex.conj_eq_iff_im.mp (RingHom.congr_fun
    (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal φ)) x)
  rw [map_mul,Complex.mul_re,h,zero_mul,sub_zero]

theorem sign_code {X : Type} (y : X → 𝓞 F) (inv : ∀ i, InvSq E (y i:F)) :
    ∃ c : X → Fin (2^finrank ℚ E), ∀ i j, c i = c j →
      ∀ φ : F →+* ℂ, 0 ≤ (φ ((y i:F)*(y j:F))).re := by
  classical
  let D := (E →+* ℂ) → Bool
  have card : Fintype.card D = 2^finrank ℚ E := by
    unfold D
    rw [Fintype.card_fun,Fintype.card_bool,NumberField.Embeddings.card]
  let c (i : X) : D := fun ψ => decide (0 ≤ (ComplexEmbedding.lift F ψ (y i:F)).re)
  refine ⟨fun i => Fintype.equivFinOfCardEq card (c i),fun i j h φ => ?_⟩
  let ψ := φ.comp (algebraMap E F)
  let f := ComplexEmbedding.lift F ψ
  have eq : c i = c j := (Fintype.equivFinOfCardEq card).injective h
  have sign : (0 ≤ (f (y i:F)).re) ↔ (0 ≤ (f (y j:F)).re) :=
    decide_eq_decide.mp (congrFun eq ψ)
  have good : 0 ≤ (f ((y i:F)*(y j:F))).re := by
    rw [real_mul]
    by_cases hi : 0 ≤ (f (y i:F)).re
    · exact mul_nonneg hi (sign.mp hi)
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hi) (le_of_not_ge (mt sign.mpr hi))
  obtain ⟨σ,hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq f φ
    (show f.comp (algebraMap E F) = ψ from ComplexEmbedding.lift_comp_algebraMap F ψ)
  obtain ⟨b,hb⟩ := ((inv i).mul (inv j)) σ.symm
  rw [← hσ,RingHom.comp_apply]
  change 0 ≤ (f (σ.symm ((y i:F)*(y j:F)))).re
  rw [hb,real_mul,sq,real_mul]
  exact mul_nonneg (mul_self_nonneg _) good


end SawinTower
end

/- Local units in a given square class. The element t is a generator of the
square root ideal after localization, so t²/x is integral and prime to P. -/
noncomputable section
namespace SawinTower
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]

theorem even_square {x : 𝓞 F} (nx : x ≠ 0) (h : EvenIdeal x) :
    ∃ J : Ideal (𝓞 F), Ideal.span {x} = J^2 := by
  classical
  obtain ⟨s,hs⟩ := Multiset.exists_smul_of_dvd_count (normalizedFactors (Ideal.span {x}))
    (k:=2) (fun P hP => Nat.dvd_of_mod_eq_zero (h P (prime_of_normalized_factor _ hP)))
  exact ⟨s.prod,by rw [← prod_normalizedFactors_eq_self (span_nz nx),hs,Multiset.prod_nsmul]⟩

theorem local_generator {J P : Ideal (𝓞 F)} (nj : J ≠ 0) (hp : P ≠ ⊤) :
    ∃ (t : 𝓞 F) (A : Ideal (𝓞 F)), Ideal.span {t} = J*A ∧ ¬A ≤ P := by
  have h : ¬J ≤ J*P := by
    intro h
    have eq := le_antisymm Ideal.mul_le_left h
    exact hp ((mul_left_cancel₀ nj (eq.trans (mul_one _).symm)).trans Ideal.one_eq_top)
  obtain ⟨t,ht,hp'⟩ := Set.not_subset.mp (show ¬(J : Set (𝓞 F)) ⊆ ↑(J*P) from h)
  obtain ⟨A,e⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr ht)
  refine ⟨t,A,e,fun le => hp' ((Ideal.span_singleton_le_iff_mem _).mp ?_)⟩
  rw [e]
  exact Ideal.mul_mono le_rfl le

theorem local_unit {x : 𝓞 F} (nx : x ≠ 0) (h : EvenIdeal x)
    (P : Ideal (𝓞 F)) (hp : P.IsPrime) :
    ∃ (u : 𝓞 F) (v : F), u ∉ P ∧ v^2 * (x:F) = (u:F) := by
  obtain ⟨J,hJ⟩ := even_square nx h
  have nj : J ≠ 0 := by intro e; apply span_nz nx; rw [hJ,e,zero_pow (by decide)]
  obtain ⟨t,A,et,na⟩ := local_generator nj hp.ne_top
  have e : Ideal.span {t^2} = Ideal.span {x} * A^2 := by
    rw [← Ideal.span_singleton_pow,et,mul_pow,hJ]
  have d : x ∣ t^2 := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp
    (e.le.trans Ideal.mul_le_left))
  obtain ⟨u,hu⟩ := d
  rw [hu,← Ideal.span_singleton_mul_span_singleton] at e
  have ne : (x:F) ≠ 0 := fun he => nx (Subtype.ext he)
  refine ⟨u,(t:F)/(x:F),?_,?_⟩
  · intro mem
    have le := (Ideal.span_singleton_le_iff_mem P).mpr mem
    rw [mul_left_cancel₀ (span_nz nx) e,sq,hp.mul_le] at le
    exact le.elim na na
  have eq : (t:F)^2 = (x:F)*(u:F) := congrArg Subtype.val hu
  rw [div_pow,eq]
  field_simp

def DiscAt (P : Ideal (𝓞 F)) (y : F) :=
  ∃ (a b : 𝓞 F) (v : F), v^2*y = ((a^2-4*b : 𝓞 F) : F) ∧ a^2-4*b ∉ P

theorem odd_disc {x : 𝓞 F} (nx : x ≠ 0) (h : EvenIdeal x)
    (P : Ideal (𝓞 F)) (hp : P.IsPrime) (odd : (2 : 𝓞 F) ∉ P) : DiscAt P (x:F) := by
  obtain ⟨u,v,nu,hv⟩ := local_unit nx h P hp
  refine ⟨0,-u,2*v,?_,?_⟩
  · change (2*v)^2*(x:F) = (0:F)^2-4*(-(u:F))
    rw [mul_pow,mul_assoc,hv]; ring
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_neg,sub_neg_eq_add,zero_add]
  intro mem
  have four := (hp.mem_or_mem mem).resolve_right nu
  exact odd ((hp.pow_mem_iff_mem 2 (by decide)).mp (by norm_num; exact four))



end SawinTower
end

/- Pass from a congruence at one prime above two to a global integral
discriminant. Other primes are cleared by a square which is a unit here. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors Pointwise
variable {F : Type} [Field F] [NumberField F]

theorem away_factor {Q I : Ideal (𝓞 F)} (pr : Prime Q) (ne : I ≠ 0) :
    ∃ A : Ideal (𝓞 F), I = Q^ordI Q I * A ∧ ¬A ≤ Q := by
  rw [ordI_mult pr ne]
  obtain ⟨A,h,n⟩ := (FiniteMultiplicity.of_prime_left pr ne).exists_eq_pow_mul_and_not_dvd
  exact ⟨A,h,mt Ideal.dvd_iff_le.mpr n⟩

theorem clear_congr {Q : Ideal (𝓞 F)} (pr : Prime Q) {e : ℕ}
    (he : ordI Q (Ideal.span {(2:𝓞 F)}) = e) {y : F} (a u : 𝓞 F) (v : F)
    (nu : u ∉ Q) (hv : v^2*y = (u:F)) (cong : a^2-u ∈ Q^(2*e)) :
    DiscAt Q y := by
  obtain ⟨A,ha,na⟩ := away_factor pr (span_nz (by norm_num : (2:𝓞 F) ≠ 0))
  rw [he] at ha
  obtain ⟨d,hd,nd⟩ := Set.not_subset.mp (show ¬(A:Set (𝓞 F)) ⊆ ↑Q from na)
  have div : (4:𝓞 F) ∣ d^2 * (a^2-u) := by
    apply Ideal.mem_span_singleton.mp
    rw [show (4:𝓞 F) = 2^2 by norm_num,← Ideal.span_singleton_pow,ha,mul_pow,← pow_mul,
      Nat.mul_comm e 2,mul_comm]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hd 2) cong
  obtain ⟨b,hb⟩ := div
  have eq : (d*a)^2-4*b = d^2*u := by rw [← hb]; ring
  refine ⟨d*a,b,(d:F)*v,?_,?_⟩
  · rw [eq,mul_pow,mul_assoc,hv]; rfl
  rw [eq]
  have p := Ideal.isPrime_of_prime pr
  exact fun h => nd ((p.pow_mem_iff_mem 2 (by decide)).mp ((p.mem_or_mem h).resolve_right nu))

theorem disc_transfer {E : Type} [Field E] [NumberField E] [Algebra E F] [IsGalois E F]
    {y : F} (inv : InvSq E y) {P Q : Ideal (𝓞 F)} (p : P.IsPrime) (q : Q.IsPrime)
    (eq : P.under (𝓞 E) = Q.under (𝓞 E)) (h : DiscAt P y) : DiscAt Q y := by
  classical
  let : Q.LiesOver (P.under (𝓞 E)) := ⟨eq⟩
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (P.under (𝓞 E)) P Q Gal(F/E)
  obtain ⟨a,b,v,hv,ne⟩ := h
  obtain ⟨c,hc⟩ := inv σ
  let f := MulSemiringAction.toRingAut Gal(F/E) (𝓞 F) σ
  have he : f (a^2-4*b) = (f a)^2-4*(f b) := by rw [map_sub,map_pow,map_mul,map_ofNat]
  refine ⟨f a,f b,σ v*c,?_,?_⟩
  · rw [← he,mul_pow,mul_assoc,← hc,← map_pow,← map_mul,hv]
    exact (algebraMap_galRestrict_apply (𝓞 E) σ _).symm
  rw [← he,← hσ]
  exact fun h => ne (Ideal.smul_mem_pointwise_smul_iff.mp (show σ • (a^2-4*b) ∈ σ • P from h))



end SawinTower
end

/- Coordinates on the successive quotients of powers of a prime ideal. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] {Q : Ideal (𝓞 F)}

def Parameter (Q : Ideal (𝓞 F)) (π : 𝓞 F) :=
  ∃ A : Ideal (𝓞 F), Ideal.span {π} = Q*A ∧ ¬ A ≤ Q

theorem Parameter.mem {π : 𝓞 F} (p : Parameter Q π) : π ∈ Q := by
  obtain ⟨A,h,-⟩ := p
  exact (Ideal.span_singleton_le_iff_mem _).mp (h.le.trans Ideal.mul_le_left)

theorem Parameter.power {π : 𝓞 F} (p : Parameter Q π) (pr : Q.IsPrime) (k : ℕ) :
    ∃ A : Ideal (𝓞 F), Ideal.span {π^k} = Q^k*A ∧ ¬ A ≤ Q := by
  obtain ⟨A,h,n⟩ := p
  refine ⟨A^k,by rw [← Ideal.span_singleton_pow,h,mul_pow],?_⟩
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (show ¬ (A:Set (𝓞 F)) ⊆ ↑Q from n)
  exact fun le => nx (pr.mem_of_pow_mem k (le (Ideal.pow_mem_pow hx k)))

theorem digit_exists {π : 𝓞 F} (p : Parameter Q π) (m : Q.IsMaximal) {k : ℕ}
    {x : 𝓞 F} (hx : x ∈ Q^k) :
    ∃ b : 𝓞 F, x-π^k*b ∈ Q^(k+1) := by
  obtain ⟨A,h,n⟩ := p.power m.isPrime k
  have sup : Q ⊔ A = ⊤ := by
    by_contra ne
    exact n (le_sup_right.trans (m.eq_of_le ne le_sup_left).ge)
  obtain ⟨q,hq,a,ha,e⟩ := Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_iff_sup_eq.mpr sup)
  have d : π^k ∣ x*a := Ideal.mem_span_singleton.mp (by rw [h]; exact Ideal.mul_mem_mul hx ha)
  obtain ⟨b,hb⟩ := d
  refine ⟨b,?_⟩
  rw [← hb,show x-x*a = x*q by linear_combination -x*e,pow_succ]
  exact Ideal.mul_mem_mul hx hq

theorem digit_cancel {π : 𝓞 F} (p : Parameter Q π) (pr : Prime Q) {k : ℕ}
    {x : 𝓞 F} (hx : π^k*x ∈ Q^(k+1)) : x ∈ Q := by
  have q := Ideal.isPrime_of_prime pr
  obtain ⟨A,h,n⟩ := p.power q k
  have le := (Ideal.span_singleton_le_iff_mem _).mpr hx
  rw [← Ideal.span_singleton_mul_span_singleton,h,mul_assoc,pow_succ] at le
  have d := Ideal.dvd_iff_le.mpr le
  obtain ⟨z,hz⟩ := d
  rw [mul_assoc] at hz
  have c : Q ∣ A * Ideal.span {x} := ⟨z,mul_left_cancel₀ (pow_ne_zero k pr.ne_zero) hz⟩
  exact (Ideal.span_singleton_le_iff_mem _).mp ((q.mul_le.mp (Ideal.dvd_iff_le.mp c)).resolve_left n)

theorem base_parameter {E : Type} [Field E] [NumberField E] [Algebra E F]
    (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤) (pr : Prime Q) :
    ∃ t : 𝓞 E, Parameter Q (algebraMap (𝓞 E) (𝓞 F) t) := by
  let q := Q.under (𝓞 E)
  let : Q.IsPrime := Ideal.isPrime_of_prime pr
  have nq : q ≠ 0 := Ideal.under_ne_bot (𝓞 E) pr.ne_zero
  have pq := Ideal.prime_of_isPrime nq (inferInstance : q.IsPrime)
  obtain ⟨t,A,ht,na⟩ := local_generator nq (Ideal.isPrime_of_prime pq).ne_top
  let f := algebraMap (𝓞 E) (𝓞 F)
  obtain ⟨B,hb,nb⟩ := away_factor pr (show q.map f ≠ 0 from Ideal.map_ne_bot_of_ne_bot nq)
  have e : ordI Q (q.map f) = 1 := by rw [ordI_map_prime ur pr pq,if_pos rfl]
  rw [e,pow_one] at hb
  refine ⟨t,B*A.map f,?_,?_⟩
  · rw [← Set.image_singleton,← Ideal.map_span,ht,Ideal.map_mul,hb,mul_assoc]
  intro h
  exact na (Ideal.map_le_iff_le_comap.mp (((Ideal.isPrime_of_prime pr).mul_le.mp h).resolve_left nb))



end SawinTower
end

/- At the odd steps 1 and 3, a square congruent to one automatically
vanishes one step further in the dyadic filtration. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {F : Type} [Field F] [NumberField F] {Q : Ideal (𝓞 F)}

def OddStep (Q : Ideal (𝓞 F)) (k : ℕ) :=
  (k = 1 ∧ (2:𝓞 F) ∈ Q) ∨ (k = 3 ∧ (2:𝓞 F) ∈ Q^2)

theorem sq_in_three (pr : Prime Q) {x : 𝓞 F} (hx : x^2 ∈ Q^3) : x ∈ Q^2 := by
  by_cases n : x = 0
  · simp [n]
  have s := (Ideal.span_singleton_le_iff_mem _).mpr hx
  rw [← Ideal.span_singleton_pow] at s
  have f := FiniteMultiplicity.of_prime_left pr (span_nz n)
  have g := FiniteMultiplicity.of_prime_left pr (pow_ne_zero 2 (span_nz n))
  have d := g.pow_dvd_iff_le_multiplicity.mp (Ideal.dvd_iff_le.mpr s)
  rw [← ordI_mult pr (pow_ne_zero 2 (span_nz n)),ordI_sq,ordI_mult pr (span_nz n)] at d
  exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp
    (f.pow_dvd_iff_le_multiplicity.mpr (by omega)))

set_option maxHeartbeats 600000 in
theorem sq_lift (pr : Prime Q) {k : ℕ} (step : OddStep Q k)
    {t : 𝓞 F} (h : t^2-1 ∈ Q^k) : t^2-1 ∈ Q^(k+1) := by
  have h2 : (2:𝓞 F) ∈ Q := by
    rcases step with ⟨_,hs⟩|⟨_,hs⟩
    · exact hs
    exact Ideal.pow_le_self (by decide : 2 ≠ 0) hs
  have nk : k ≠ 0 := by rcases step with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have e : (t-1)^2 = (t^2-1)-2*(t-1) := by ring
  have mem : t-1 ∈ Q := (Ideal.isPrime_of_prime pr).mem_of_pow_mem 2 (by
    rw [e]
    exact Q.sub_mem (Ideal.pow_le_self nk h) (Ideal.mul_mem_right _ _ h2))
  have back : t^2-1 = (t-1)^2+2*(t-1) := by ring
  rcases step with ⟨rfl,hs⟩|⟨rfl,hs⟩
  · rw [back]
    exact Ideal.add_mem _ (Ideal.pow_mem_pow mem 2) (by rw [show 1+1=2 by decide,sq]; exact Ideal.mul_mem_mul hs mem)
  have b : t-1 ∈ Q^2 := sq_in_three pr (by
    rw [e]
    exact Ideal.sub_mem _ h (by rw [show 3=2+1 by decide,pow_succ]; exact Ideal.mul_mem_mul hs mem))
  rw [back,show 3+1=2+2 by decide,pow_add]
  exact Ideal.add_mem _ (by rw [sq (t-1)]; exact Ideal.mul_mem_mul b b) (Ideal.mul_mem_mul hs b)

theorem near_mul {I : Ideal (𝓞 F)} {u v : 𝓞 F} (hu : u-1 ∈ I) (hv : v-1 ∈ I) :
    u*v-1 ∈ I := by
  rw [show u*v-1 = u*(v-1)+(u-1) by ring]
  exact I.add_mem (I.mul_mem_left _ hv) hu

theorem near_unit (pr : Prime Q) {k : ℕ} (nk : k ≠ 0) {u : 𝓞 F} (hu : u-1 ∈ Q^k) : u ∉ Q := by
  intro h
  have one := Q.sub_mem h (Ideal.pow_le_self nk hu)
  rw [sub_sub_cancel] at one
  exact (Ideal.isPrime_of_prime pr).ne_top ((Ideal.eq_top_iff_one Q).mpr one)

theorem near_cancel (pr : Prime Q) {u x : 𝓞 F} (nu : u ∉ Q) {k : ℕ}
    (h : u*x ∈ Q^k) : x ∈ Q^k := by
  by_cases nx : x = 0
  · simp [nx]
  have n := span_nz (show u ≠ 0 from fun e => nu (by rw [e]; exact Q.zero_mem))
  have m := span_nz nx
  have a := (Ideal.span_singleton_le_iff_mem _).mpr h
  rw [← Ideal.span_singleton_mul_span_singleton] at a
  have b := (FiniteMultiplicity.of_prime_left pr (mul_ne_zero n m)).pow_dvd_iff_le_multiplicity.mp
    (Ideal.dvd_iff_le.mpr a)
  have z : ordI Q (Ideal.span {u}) = 0 := by
    apply Multiset.count_eq_zero.mpr
    exact fun h => nu ((Ideal.span_singleton_le_iff_mem _).mp
      (Ideal.dvd_iff_le.mp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h)))
  rw [← ordI_mult pr (mul_ne_zero n m),ordI_mul _ n m,z,zero_add,ordI_mult pr m] at b
  exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp
    ((FiniteMultiplicity.of_prime_left pr m).pow_dvd_iff_le_multiplicity.mpr b))



end SawinTower
end

/- Frobenius acts trivially on the first relevant digit of an invariant
square class. The parameter is chosen downstairs, so Frobenius fixes it. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  {Q : Ideal (𝓞 F)}

theorem fixed_digit (pr : Prime Q) {k : ℕ} (step : OddStep Q k)
    (σ : Gal(F/E)) (f : 𝓞 F ≃+* 𝓞 F) (hf : ∀ x, (f x:F) = σ (x:F))
    (stab : Q.map f = Q) {π : 𝓞 F} (p : Parameter Q π) (fix : f π = π)
    {u b : 𝓞 F} (inv : InvSq E (u:F)) (mem : u-1 ∈ Q^k)
    (hb : u-1-π^k*b ∈ Q^(k+1)) : f b - b ∈ Q := by
  have act {x : 𝓞 F} {n : ℕ} (h : x ∈ Q^n) : f x ∈ Q^n := by
    have e := Ideal.mem_map_of_mem f h
    rwa [Ideal.map_pow,stab] at e
  have fm := act mem
  rw [map_sub,map_one] at fm
  obtain ⟨a,ha⟩ := inv σ
  obtain ⟨t,ht⟩ := int_of_square (f u * u) (x:=a*(u:F)) (by
    change _ = (f u:F) * (u:F)
    rw [hf,ha]; ring)
  have h := sq_lift pr step (t:=t) (by rw [ht]; exact near_mul fm mem)
  rw [ht] at h
  have g := sq_lift pr step (t:=u) (by rw [sq]; exact near_mul mem mem)
  have nk : k ≠ 0 := by rcases step with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have sub : f u - u ∈ Q^(k+1) := by
    apply near_cancel pr (near_unit pr nk mem)
    rw [show u*(f u-u) = (f u*u-1)-(u^2-1) by ring]
    exact Ideal.sub_mem _ h g
  have fb := act hb
  rw [map_sub,map_sub,map_one,map_mul,map_pow,fix] at fb
  apply digit_cancel p pr (k:=k)
  rw [show π^k*(f b-b) = (f u-u)-((f u-1-π^k*f b)-(u-1-π^k*b)) by ring]
  exact Ideal.sub_mem _ sub (Ideal.sub_mem _ fb hb)

theorem fixed_residue [IsGalois E F] (pr : Prime Q) {k : ℕ} (step : OddStep Q k)
    {t : 𝓞 E} (p : Parameter Q (algebraMap (𝓞 E) (𝓞 F) t))
    {u b : 𝓞 F} (inv : InvSq E (u:F)) (mem : u-1 ∈ Q^k)
    (hb : u-1-(algebraMap (𝓞 E) (𝓞 F) t)^k*b ∈ Q^(k+1)) :
    let z := Ideal.Quotient.mk Q b
    z ^ Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) = z := by
  classical
  let : Q.IsPrime := Ideal.isPrime_of_prime pr
  let : Q.IsMaximal := (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
  let P := Q.under (𝓞 E)
  let : P.IsMaximal := Ideal.IsMaximal.under (𝓞 E) Q
  let : Q.LiesOver P := ⟨rfl⟩
  let := Fintype.ofFinite (𝓞 E ⧸ P)
  let := Fintype.ofFinite (𝓞 F ⧸ Q)
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field Q
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 E ⧸ P) (𝓞 F ⧸ Q)
  obtain ⟨τ,hτ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(F/E) P Q frob
  let f := MulSemiringAction.toRingAut Gal(F/E) (𝓞 F) τ.val
  have h := fixed_digit pr step τ.val f (fun x => algebraMap_galRestrict_apply (𝓞 E) τ.val x)
    (show Q.map f = Q from τ.property) p
    (Subtype.ext ((algebraMap_galRestrict_apply (𝓞 E) τ.val (algebraMap (𝓞 E) (𝓞 F) t)).trans (τ.val.commutes (t:E)))) inv mem hb
  have e : Ideal.Quotient.mk Q (τ • b) = Ideal.Quotient.mk Q b := Ideal.Quotient.eq.mpr h
  rw [← Ideal.Quotient.stabilizerHom_apply Q P Gal(F/E) τ b,hτ,
    FiniteField.frobeniusAlgEquivOfAlgebraic_apply] at e
  change (Ideal.Quotient.mk Q b)^Nat.card (𝓞 E ⧸ P) = _
  rwa [Nat.card_eq_fintype_card]


end SawinTower
end

/- Each odd digit takes at most as many values as the residue field
downstairs, independently of the residue degree upstairs. -/
noncomputable section
namespace SawinTower
open NumberField Module Polynomial
open scoped NumberField

theorem fixed_labels {K X : Type} [Field K] {n : ℕ} (hn : 1 < n)
    (z : X → K) (hz : ∀ i, (z i)^n = z i) :
    ∃ c : X → Fin n, ∀ i j, c i = c j → z i = z j := by
  classical
  let f : Polynomial K := Polynomial.X^n - Polynomial.X
  have deg : f.natDegree = n := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X,natDegree_X_pow]; exact hn),
      natDegree_X_pow]
  have ne : f ≠ 0 := by intro h; rw [h,natDegree_zero] at deg; omega
  let S := f.roots.toFinset
  have size : Fintype.card S ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans_eq deg)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  have mem (i : X) : z i ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr
    (by simp [Polynomial.IsRoot,f,hz]))
  exact ⟨fun i => e ⟨z i,mem i⟩,fun i j h => congrArg Subtype.val (e.injective h)⟩

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F] {Q : Ideal (𝓞 F)}

theorem digit_code {X : Type} (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (pr : Prime Q) {k : ℕ} (step : OddStep Q k)
    (u : X → 𝓞 F) (inv : ∀ i, InvSq E (u i:F)) (mem : ∀ i, u i-1 ∈ Q^k) :
    ∃ c : X → Fin (Nat.card (𝓞 E ⧸ Q.under (𝓞 E))),
      ∀ i j, c i = c j → u i * u j - 1 ∈ Q^(k+1) := by
  classical
  let : Q.IsMaximal := (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
  let P := Q.under (𝓞 E)
  let : P.IsMaximal := Ideal.IsMaximal.under (𝓞 E) Q
  let := Fintype.ofFinite (𝓞 E ⧸ P)
  let := Ideal.Quotient.field Q
  obtain ⟨t,p⟩ := base_parameter ur pr
  let π := algebraMap (𝓞 E) (𝓞 F) t
  choose b hb using fun i => digit_exists p (inferInstance : Q.IsMaximal) (mem i)
  have large : 1 < Nat.card (𝓞 E ⧸ P) := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  obtain ⟨c,hc⟩ := fixed_labels large (fun i => Ideal.Quotient.mk Q (b i))
    (fun i => fixed_residue pr step p (inv i) (mem i) (hb i))
  refine ⟨c,fun i j e => ?_⟩
  have a := Ideal.Quotient.eq.mp (hc i j e)
  have m : π^k*(b i-b j) ∈ Q^(k+1) := by rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow p.mem _) a
  have diff : u i-u j ∈ Q^(k+1) := by
    rw [show u i-u j = ((u i-1-π^k*b i)-(u j-1-π^k*b j))+π^k*(b i-b j) by ring]
    exact Ideal.add_mem _ (Ideal.sub_mem _ (hb i) (hb j)) m
  have sqj := sq_lift pr step (t:=u j) (by rw [sq]; exact near_mul (mem j) (mem j))
  rw [show u i*u j-1 = (u i-u j)*u j+((u j)^2-1) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ diff) sqj


end SawinTower
end

/- Normalize units by squares, first in the residue field and then at
the second digit in the ramified quadratic case. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  {Q : Ideal (𝓞 F)}

theorem square_surj {K : Type} [Field K] [Finite K] (two : (2:K) = 0) (x : K) :
    ∃ t : K, t^2 = x := by
  apply Finite.surjective_of_injective (f:=fun t : K => t^2) _ x
  intro a b h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact e
  rw [e]
  exact neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,two,zero_mul])

theorem residue_normalize (m : Q.IsMaximal) (two : (2:𝓞 F) ∈ Q) {u : 𝓞 F} (nu : u ∉ Q) :
    ∃ a : 𝓞 F, a^2*u-1 ∈ Q := by
  let := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  have z : (2:𝓞 F ⧸ Q) = 0 := by rw [← map_ofNat f 2]; exact Ideal.Quotient.eq_zero_iff_mem.mpr two
  have ne : f u ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp nu
  obtain ⟨t,ht⟩ := square_surj z (f u)⁻¹
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨a,Ideal.Quotient.eq.mp ?_⟩
  rw [map_mul,map_pow,ht,map_one]
  exact inv_mul_cancel₀ ne

theorem adjust_second (pr : Prime Q) (two : (2:𝓞 F) ∈ Q^2)
    {u : 𝓞 F} (hu : u-1 ∈ Q^2) :
    ∃ a : 𝓞 F, a^2*u-1 ∈ Q^3 := by
  let m := (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
  let := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  have z : (2:𝓞 F ⧸ Q) = 0 := by
    rw [← map_ofNat f 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self (by decide : 2 ≠ 0) two)
  obtain ⟨π,A,hπ,nA⟩ := local_generator pr.ne_zero m.ne_top
  have p : Parameter Q π := ⟨A,hπ,nA⟩
  obtain ⟨b,hb⟩ := digit_exists p m hu
  obtain ⟨t,ht⟩ := square_surj z (-f b)
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective t
  have cc : c^2+b ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_add,map_pow,ht]; exact neg_add_cancel _)
  let w := π*c
  have mw : w ∈ Q := Ideal.mul_mem_right _ _ p.mem
  have cross : 2*w ∈ Q^3 := by rw [show 3=2+1 by decide,pow_succ]; exact Ideal.mul_mem_mul two mw
  have sum : w^2+(u-1) ∈ Q^3 := by
    rw [show w^2+(u-1) = π^2*(c^2+b)+(u-1-π^2*b) by unfold w; ring]
    apply Ideal.add_mem _ _ hb
    rw [pow_succ Q 2]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow p.mem 2) cc
  have prod : w^2*(u-1) ∈ Q^3 := by
    rw [show 3=2+1 by decide,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow mw 2) (Ideal.pow_le_self (by decide : 2 ≠ 0) hu)
  refine ⟨1+w,?_⟩
  rw [show (1+w)^2*u-1 = (2*w)*u+(w^2+(u-1))+w^2*(u-1) by ring]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ cross) sum) prod


end SawinTower
end

/- One or two residue digits at the chosen prime, depending on the
absolute ramification index. Multiply by a common reference in each fiber. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F] {Q : Ideal (𝓞 F)}

theorem unit_code {X : Type} (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (pr : Prime Q) {e : ℕ} (he : e = 1 ∨ e = 2) (two : (2:𝓞 F) ∈ Q^e)
    (u : X → 𝓞 F) (inv : ∀ i, InvSq E (u i:F)) (mem : ∀ i, u i-1 ∈ Q) :
    ∃ c : X → Fin (Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) ^ e),
      ∀ i j, c i = c j → ∃ a : 𝓞 F, a^2*(u i*u j)-1 ∈ Q^(2*e) := by
  classical
  have step : OddStep Q 1 := Or.inl ⟨rfl,Ideal.pow_le_self (by omega : e ≠ 0) two⟩
  obtain ⟨c,hc⟩ := digit_code ur pr step u inv (fun i => by rw [pow_one]; exact mem i)
  rcases he with rfl|rfl
  · rw [pow_one]
    refine ⟨c,fun i j h => ⟨1,?_⟩⟩
    rw [one_pow,one_mul]; exact hc i j h
  obtain ⟨r,hr,same⟩ := ref_choice c
  choose a ha using fun i => adjust_second pr two (hc _ _ (hr i))
  let w := fun i => a i ^ 2 * (u i*u (r i))
  have nw (i : X) : w i ∉ Q := near_unit pr (by decide : 3 ≠ 0) (ha i)
  have na (i : X) : (a i:F) ≠ 0 := by
    intro h
    have eq : a i = 0 := Subtype.ext h
    apply nw i
    simp [w,eq]
  have iw (i : X) : InvSq E (w i:F) := inv_scale ((inv i).mul (inv (r i))) (na i)
  obtain ⟨d,hd⟩ := digit_code ur pr (k:=3) (Or.inr ⟨rfl,two⟩) w iw ha
  let n := Nat.card (𝓞 E ⧸ Q.under (𝓞 E))
  have card : Fintype.card (Fin n × Fin n) = n^2 := by simp [sq]
  let l := Fintype.equivFinOfCardEq card
  refine ⟨fun i => l (c i,d i),fun i j h => ?_⟩
  have eq : (c i,d i) = (c j,d j) := l.injective h
  have er := same i j (congrArg Prod.fst eq)
  have m := hd i j (congrArg Prod.snd eq)
  unfold w at m
  rw [er] at m
  refine ⟨a i*a j*u (r j),?_⟩
  rw [show (a i*a j*u (r j))^2*(u i*u j) =
    a i^2*(u i*u (r j))*(a j^2*(u j*u (r j))) by ring]
  exact m

theorem normalize_unit {x : 𝓞 F} (nx : x ≠ 0) (h : EvenIdeal x)
    (m : Q.IsMaximal) (two : (2:𝓞 F) ∈ Q) :
    ∃ (u : 𝓞 F) (v : F), u-1 ∈ Q ∧ v^2 * (x:F) = (u:F) := by
  obtain ⟨z,w,nz,hw⟩ := local_unit nx h Q m.isPrime
  obtain ⟨a,ha⟩ := residue_normalize m two nz
  exact ⟨a^2*z,(a:F)*w,ha,by rw [mul_pow,mul_assoc,hw]; rfl⟩

theorem place_code {X : Type} (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (pr : Prime Q) {e : ℕ} (he : e = 1 ∨ e = 2) (val : ordI Q (Ideal.span {(2:𝓞 F)}) = e)
    (y : X → 𝓞 F) (ny : ∀ i, y i ≠ 0) (inv : ∀ i, InvSq E (y i:F)) (ev : ∀ i, EvenIdeal (y i)) :
    ∃ c : X → Fin (Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) ^ e),
      ∀ i j, c i = c j → DiscAt Q ((y i:F)*(y j:F)) := by
  have two : (2:𝓞 F) ∈ Q^e := by
    rw [← val,ordI_mult pr (span_nz (by norm_num : (2:𝓞 F) ≠ 0))]
    exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp (pow_multiplicity_dvd _ _))
  have m := (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
  choose u v mem hv using fun i => normalize_unit (ny i) (ev i) m (Ideal.pow_le_self (by omega : e ≠ 0) two)
  have iv (i : X) : InvSq E (u i:F) := by
    rw [← hv]
    apply inv_scale (inv i)
    intro h
    have eq : u i = 0 := Subtype.ext (show (u i:F) = 0 by rw [← hv,h]; simp)
    exact near_unit pr (by decide : 1 ≠ 0) (by rw [pow_one]; exact mem i : u i-1 ∈ Q^1)
      (eq.symm ▸ Q.zero_mem)
  obtain ⟨c,hc⟩ := unit_code ur pr he two u iv mem
  refine ⟨c,fun i j h => ?_⟩
  obtain ⟨a,ha⟩ := hc _ _ h
  refine clear_congr pr val 1 (a^2*(u i*u j)) ((a:F)*(v i*v j))
    (near_unit pr (by omega : 2*e ≠ 0) ha) ?_ ?_
  · rw [mul_pow,mul_pow,mul_assoc,mul_mul_mul_comm (v i^2) (v j^2),hv,hv]; rfl
  rw [one_pow,← neg_sub]
  exact (Q^(2*e)).neg_mem ha


end SawinTower
end

/- Combine the places above two. The sum of the residue degrees
weighted by the ramification indices equals the absolute degree. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

abbrev twoZ : Ideal ℤ := Ideal.span {(2:ℤ)}

theorem two_max : twoZ.IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (2:ℤ) ≠ 0)).mpr
    (by norm_num : Prime (2:ℤ))).isMaximal (by simp [twoZ])

theorem two_over {Q : Ideal (𝓞 F)} (pr : Q.IsPrime) (two : (2:𝓞 F) ∈ Q) : Q.LiesOver twoZ := by
  apply (Ideal.liesOver_iff _ _).mpr
  apply two_max.eq_of_le (Ideal.IsPrime.under ℤ Q).ne_top
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change algebraMap ℤ (𝓞 F) 2 ∈ Q
  simpa using two

theorem two_ord (Q : Ideal (𝓞 F)) [Q.LiesOver twoZ] :
    ordI Q (Ideal.span {(2:𝓞 F)}) = Q.ramificationIdx ℤ := by
  have h : twoZ.map (algebraMap ℤ (𝓞 F)) = Ideal.span {(2:𝓞 F)} := by
    rw [twoZ,Ideal.map_span,Set.image_singleton,map_ofNat]
  have n : twoZ.map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by rw [h]; simp
  rw [← h,Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count twoZ Q n]
  rfl

abbrev Dyad (E : Type) [Field E] [NumberField E] := ↥(twoZ.primesOver (𝓞 E))

def weight (P : Dyad E) := P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ

theorem dyad_sum (E : Type) [Field E] [NumberField E] [Fintype (Dyad E)] :
    ∑ P : Dyad E, weight P = finrank ℚ E := by
  let : twoZ.IsPrime := two_max.isPrime
  exact (Ideal.sum_ramification_inertia_eq_finrank twoZ (𝓞 E)).trans (RingOfIntegers.rank E)

theorem dyad_small (base : finrank ℚ E ≤ 2) (P : Dyad E) :
    P.val.ramificationIdx ℤ = 1 ∨ P.val.ramificationIdx ℤ = 2 := by
  classical
  let : Fintype (Dyad E) := (Algebra.QuasiFinite.finite_primesOver twoZ).fintype
  have h : weight P ≤ ∑ p : Dyad E, weight p :=
    Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ P)
  rw [dyad_sum] at h
  have a := Ideal.ramificationIdx_pos P.val ℤ
  have b := Ideal.inertiaDeg_pos P.val ℤ
  have le := (Nat.le_mul_of_pos_right (P.val.ramificationIdx ℤ) b).trans h
  omega

theorem dyad_code {X : Type} (base : finrank ℚ E ≤ 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (y : X → 𝓞 F) (ny : ∀ i, y i ≠ 0) (inv : ∀ i, InvSq E (y i:F)) (ev : ∀ i, EvenIdeal (y i))
    (P : Dyad E) :
    ∃ c : X → Fin (2^weight P), ∀ i j, c i = c j →
      ∀ Q : Ideal (𝓞 F), Q.IsPrime → Q.under (𝓞 E) = P.val → DiscAt Q ((y i:F)*(y j:F)) := by
  classical
  obtain ⟨R⟩ := Ideal.nonempty_primesOver (S:=𝓞 F) P.val
  let : R.val.LiesOver twoZ := Ideal.LiesOver.trans R.val P.val _
  have nr : R.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p:=twoZ) (by simp [twoZ]) R.val
  have pr := Ideal.prime_of_isPrime nr (inferInstance : R.val.IsPrime)
  have val := two_ord R.val
  rw [Ideal.ramificationIdx_tower (R:=ℤ) P.val R.val,local_index_one ur R.val,mul_one] at val
  have e : R.val.under (𝓞 E) = P.val := (Ideal.over_def R.val P.val).symm
  have np := Ideal.ne_bot_of_mem_primesOver (show twoZ ≠ ⊥ by simp [twoZ]) P.property
  let : P.val.IsMaximal := (inferInstance : P.val.IsPrime).isMaximal np
  have card : Nat.card (𝓞 E ⧸ R.val.under (𝓞 E)) ^ P.val.ramificationIdx ℤ = 2^weight P := by
    rw [e,residue_card Nat.prime_two,← pow_mul,Nat.mul_comm]
    rfl
  obtain ⟨c,hc⟩ := place_code ur pr (dyad_small base P) val y ny inv ev
  refine ⟨fun i => Fin.cast card (c i),fun i j h Q q eq => ?_⟩
  exact disc_transfer ((inv i).mul (inv j)) (Ideal.isPrime_of_prime pr) q (e.trans eq.symm)
    (hc i j (Fin.ext (congrArg (Fin.val (n:=2^weight P)) h)))



theorem finite_code {X : Type} (base : finrank ℚ E ≤ 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (y : X → 𝓞 F) (ny : ∀ i, y i ≠ 0) (inv : ∀ i, InvSq E (y i:F)) (ev : ∀ i, EvenIdeal (y i)) :
    ∃ c : X → Fin (2^finrank ℚ E), ∀ i j, c i = c j →
      ∀ Q : Ideal (𝓞 F), Q.IsMaximal → DiscAt Q ((y i:F)*(y j:F)) := by
  classical
  let : Fintype (Dyad E) := (Algebra.QuasiFinite.finite_primesOver twoZ).fintype
  choose c hc using dyad_code base ur y ny inv ev
  let D := (P : Dyad E) → Fin (2^weight P)
  have size : Fintype.card D = 2^finrank ℚ E := by
    unfold D
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin,Finset.prod_pow_eq_pow_sum,dyad_sum]
  let l := Fintype.equivFinOfCardEq size
  refine ⟨fun i => l (fun P => c P i),fun i j h Q m => ?_⟩
  by_cases two : (2:𝓞 F) ∈ Q
  · let : Q.LiesOver twoZ := two_over m.isPrime two
    let P := Q.under (𝓞 E)
    let : P.LiesOver twoZ := Ideal.LiesOver.tower_bot Q P _
    let p : Dyad E := ⟨P,inferInstance,inferInstance⟩
    exact hc p i j (congrFun (l.injective h) p) Q m.isPrime rfl
  have ev' : EvenIdeal (y i * y j) := by
    intro P pr
    rw [← Ideal.span_singleton_mul_span_singleton,ordI_mul _ (span_nz (ny i)) (span_nz (ny j))]
    have a := ev i P pr
    have b := ev j P pr
    omega
  exact odd_disc (mul_ne_zero (ny i) (ny j)) ev' Q m.isPrime two

theorem even_code_proved : EvenCode := by
  classical
  intro E F _ _ _ _ _ _ _ _ base _ ur X _ y ny inv ev
  obtain ⟨a,ha⟩ := sign_code y inv
  obtain ⟨b,hb⟩ := finite_code base ur y ny inv ev
  let n := 2^finrank ℚ E
  have size : Fintype.card (Fin n × Fin n) = 2^(finrank ℚ E + finrank ℚ E) := by
    rw [Fintype.card_prod,Fintype.card_fin,pow_add]
  let l := Fintype.equivFinOfCardEq size
  exact ⟨fun i => l (a i,b i),fun i j h =>
    ⟨ha i j (congrArg Prod.fst (l.injective h)),hb i j (congrArg Prod.snd (l.injective h))⟩⟩

theorem defect_proved : DefectCount := defect_of_even even_code_proved


end SawinTower
end

open SawinTower SawinGS

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R4_H1_R1_H1_R1.H2 := by
  intro E F _ _ _ _ _ _ _ _ base pg ur
  dsimp only
  intro full I _ y ny inv big
  apply defect_proved E F base pg ur full I y ny inv
  change 4 * Nat.card (characters Gal(F/E)) < Nat.card I at big
  rw [char_card] at big
  rw [pow_add,mul_comm]
  exact big
